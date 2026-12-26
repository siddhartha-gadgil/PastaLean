// Live fuzzy search over assets/search-index.json. The index is one entry per page and
// per <h2>; matching, ranking and highlighting all happen here, with no dependencies.
(function () {
  var box = document.getElementById("search");
  var input = document.getElementById("q");
  var panel = document.getElementById("qr");
  if (!box || !input || !panel) return;

  var index = null, loading = null, hits = [], sel = -1;

  function load() {
    if (index) return Promise.resolve(index);
    if (!loading) {
      loading = fetch(window.searchIndexUrl)
        .then(function (r) { return r.json(); })
        .then(function (j) { index = j; return j; })
        .catch(function () { index = []; return index; });
    }
    return loading;
  }

  // Subsequence match: returns the matched character positions, or null. Preferring the
  // earliest match keeps the highlight tight on the part of the string the user typed.
  function fuzzy(needle, hay) {
    var pos = [], i = 0;
    for (var j = 0; j < hay.length && i < needle.length; j++) {
      if (hay.charCodeAt(j) === needle.charCodeAt(i)) { pos.push(j); i++; }
    }
    return i === needle.length ? pos : null;
  }

  // Higher is better. A whole-word or prefix hit beats a scattered subsequence, and a
  // match in the title beats one in the body.
  function score(q, text, weight) {
    var low = text.toLowerCase(), at = low.indexOf(q);
    if (at === 0) return 1000 * weight;
    if (at > 0) return (/[^a-z0-9]/.test(low.charAt(at - 1)) ? 700 : 500) * weight
                       - Math.min(at, 200) * 0.2;
    var pos = fuzzy(q, low);
    if (!pos) return 0;
    var span = pos[pos.length - 1] - pos[0] + 1;
    return (260 - Math.min(span - q.length, 200)) * weight;
  }

  function mark(text, q) {
    var low = text.toLowerCase(), at = low.indexOf(q);
    if (at < 0) return esc(text);
    return esc(text.slice(0, at)) + "<mark>" + esc(text.slice(at, at + q.length)) +
           "</mark>" + esc(text.slice(at + q.length));
  }

  function esc(s) {
    return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }

  // A window of the body around the first occurrence, so the result shows the match in
  // context rather than the opening words of the section.
  function snippet(text, q) {
    var at = text.toLowerCase().indexOf(q);
    if (at < 0) return esc(text.slice(0, 120));
    var from = Math.max(0, at - 45);
    return (from ? "… " : "") + mark(text.slice(from, from + 150), q);
  }

  // Every word of the query has to match somewhere, so "list comp" finds the page about
  // list comprehensions rather than every page holding either word.
  function search(q) {
    var terms = q.split(/\s+/).filter(Boolean), out = [];
    for (var i = 0; i < index.length; i++) {
      var e = index[i], s = 0, ok = true;
      for (var k = 0; k < terms.length && ok; k++) {
        var t = terms[k];
        var one = score(t, e.t, 3) + score(t, e.s, 1.2) + score(t, e.x, 0.35);
        if (one > 0) s += one; else ok = false;
      }
      // A whole page outranks one of its sections when both match equally well.
      if (ok && s > 0) out.push({ e: e, s: e.u.indexOf("#") < 0 ? s * 1.08 : s });
    }
    out.sort(function (a, b) { return b.s - a.s; });
    return out.slice(0, 12).map(function (o) { return o.e; });
  }

  function render(q) {
    var hl = q.split(/\s+/).filter(Boolean).sort(function (a, b) {
      return b.length - a.length;
    })[0] || q;
    if (!hits.length) {
      panel.innerHTML = '<p class="empty">No matches for “' + esc(q) + '”.</p>';
    } else {
      panel.innerHTML = hits.map(function (e, i) {
        return '<a class="hit' + (i === sel ? " on" : "") + '" href="' +
               (window.siteRoot || "") + e.u + '">' +
               '<span class="hit-t">' + mark(e.t, hl) + "</span>" +
               (e.s ? '<span class="hit-s">' + esc(e.s) + "</span>" : "") +
               '<span class="hit-x">' + snippet(e.x, hl) + "</span></a>";
      }).join("");
    }
    panel.hidden = false;
  }

  function close() { panel.hidden = true; sel = -1; }

  input.addEventListener("input", function () {
    var q = input.value.trim().toLowerCase();
    if (q.length < 2) { close(); return; }
    load().then(function () {
      if (input.value.trim().toLowerCase() !== q) return;
      hits = search(q); sel = -1; render(q);
    });
  });

  input.addEventListener("focus", load);

  input.addEventListener("keydown", function (ev) {
    if (ev.key === "Escape") { close(); input.blur(); return; }
    if (panel.hidden || !hits.length) return;
    if (ev.key === "ArrowDown" || ev.key === "ArrowUp") {
      ev.preventDefault();
      sel = (sel + (ev.key === "ArrowDown" ? 1 : hits.length) ) % hits.length;
      render(input.value.trim().toLowerCase());
      var on = panel.querySelector(".hit.on");
      if (on) on.scrollIntoView({ block: "nearest" });
    } else if (ev.key === "Enter") {
      ev.preventDefault();
      var go = hits[sel < 0 ? 0 : sel];
      if (go) location.href = (window.siteRoot || "") + go.u;
    }
  });

  document.addEventListener("click", function (ev) {
    if (!box.contains(ev.target)) close();
  });

  document.addEventListener("keydown", function (ev) {
    if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === "k") {
      ev.preventDefault(); input.focus(); input.select();
    } else if (ev.key === "/" && document.activeElement !== input &&
               !/^(INPUT|TEXTAREA)$/.test(document.activeElement.tagName)) {
      ev.preventDefault(); input.focus();
    }
  });
})();
