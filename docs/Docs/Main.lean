import VersoManual
import Docs.Site

open Verso.Genre Manual

def theme : CSS := include_str "../assets/theme.css"

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraCss := {theme}
  sourceLink := some "https://github.com/siddhartha-gadgil/PastaLean"
  issueLink := some "https://github.com/siddhartha-gadgil/PastaLean/issues"

def main (args : List String) : IO UInt32 :=
  manualMain (%doc Docs.Site) (options := args) (config := config)
