import VersoManual
import Manual

open Verso Doc Genre Manual

def main := manualMain (%doc Manual) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
})
