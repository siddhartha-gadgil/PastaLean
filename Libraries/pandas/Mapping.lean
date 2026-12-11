import Libraries.pandas.Dispatch
import Libraries.pandas.CSV
import Libraries.pandas.Subscript

namespace Libraries.pandas

/-- Registry mapping imported `pandas` members (and DataFrame/Series methods) to Lean runtime
functions. `DataFrame`/`Series` are the module constructors; the remaining entries are the
method/attribute names dispatched on a frame or series value.

Methods that exist on **both** `Series` and `DataFrame` (`sum`, `mean`, `head`, …) map to the
overload typeclass methods from `Dispatch.lean`, so instance resolution selects the right
implementation from the receiver's type. Methods unique to one type map to it directly. -/
def pandasMembers : List (String × Lean.Name) :=
  [ -- Constructors & I/O
  ("DataFrame", ``Libraries.pandas.DataFrame.pyDataFrame),
  ("Series", ``Libraries.pandas.Series.ofList),
  ("read_csv", ``Libraries.pandas.readCsv),
  ("to_csv", ``Libraries.pandas.DataFrame.toCsv),
  ("groupby", ``Libraries.pandas.DataFrame.groupby),
  -- Overloaded methods (Series *and* DataFrame) — dispatched by instance on the receiver type
  ("sum", ``Libraries.pandas.PySum.pySum),
  ("mean", ``Libraries.pandas.PyMean.pyMean),
  ("min", ``Libraries.pandas.PyMin.pyMin),
  ("max", ``Libraries.pandas.PyMax.pyMax),
  ("std", ``Libraries.pandas.PyStd.pyStd),
  ("describe", ``Libraries.pandas.PyDescribe.pyDescribe),
  ("head", ``Libraries.pandas.PyHead.pyHead),
  ("tail", ``Libraries.pandas.PyTail.pyTail),
  -- DataFrame-only attributes / access
  ("columns", ``Libraries.pandas.DataFrame.getColumns),
  ("index", ``Libraries.pandas.DataFrame.getIndex),
  ("shape", ``Libraries.pandas.DataFrame.shape),
  ("empty", ``Libraries.pandas.DataFrame.empty),
  ("at", ``Libraries.pandas.DataFrame.getAt),
  ("iat", ``Libraries.pandas.DataFrame.iat),
  ("insert", ``Libraries.pandas.DataFrame.insert),
  ("drop", ``Libraries.pandas.DataFrame.dropColumn),
  -- Series-only access
  ("iloc", ``Libraries.pandas.Series.iloc),
  ("loc", ``Libraries.pandas.Series.loc)
  ]

/-- Lookup over `pandasMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonPandasMemberMap? (member : String) : Option Lean.Name := pandasMembers.lookup member

end Libraries.pandas
