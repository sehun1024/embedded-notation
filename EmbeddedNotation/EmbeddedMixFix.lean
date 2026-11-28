import Lean
import EmbeddedNotation.EmbeddedNotationCore

open Lean Elab Command
open Lean.Parser
open Lean.Parser.Command
open Lean.Parser.Term

/-! # Implementation of Embedded Notation Mixfix

Embedded Notation Version Analogue of MixFix

-/

namespace EmbeddedNotation

def embeddedPrefix := leading_parser "embedded_prefix"
def embeddedInfix := leading_parser "embedded_infix"
def embeddedInfixl := leading_parser "embedded_infixl"
def embeddedInfixr := leading_parser "embedded_infixr"
def embeddedPostfix := leading_parser "embedded_postfix"

def embeddedMixfixKind :=
  embeddedPrefix <|> embeddedInfix <|> embeddedInfixl <|>
    embeddedInfixr <|> embeddedPostfix

/--
This is an analogue version of Lean default Mixfix.lean
-/
@[command_parser] def embeddedMixfix := leading_parser
  optional docComment >> optional attributes >> attrKind >> embeddedMixfixKind >>
  precedence >> optNamedName >> optNamedPrio >> ppSpace >> embeddedNotationItem >>
  atomic (" : " >> Parser.ident) >> darrow >> termParser

@[macro embeddedMixfix] def expandEmbeddedMixfix : Macro := fun stx =>
  withAttrKindGlobal stx fun stx => do
    match stx with
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixl:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec $op rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec1 : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_infixr:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      let prec1 := quote <| (← evalPrec prec) + 1
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        lhs:$prec1 $op
        rhs:$prec : $cat => $f lhs rhs)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_prefix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op arg:$prec : $cat => $f arg)
    | `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_postfix:$prec $[(name := $name)]? $[(priority := $prio)]?
        $op:embeddedNotationItem : $cat:ident => $f:term) =>
      `($[$doc?:docComment]? $[@[$attrs?,*]]?
        embedded_notation:$prec $[(name := $name)]? $[(priority := $prio)]?
        arg:$prec $op : $cat => $f arg)
    | _ => Macro.throwUnsupported
where
  withAttrKindGlobal (stx : Syntax) (expand : Syntax → MacroM Syntax) : MacroM Syntax := do
    let attrKind := stx[2]
    let stx := stx.setArg 2 mkAttrKindGlobal
    let expanded ← expand stx
    return expanded.setArg 2 attrKind

end EmbeddedNotation
