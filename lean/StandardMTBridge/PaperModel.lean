import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The textbook model: one-way endmarked multitape Turing machines

Mathlib only; nothing of `C1Challenge` is imported. This file is the destination of the bridge and is defined before
either compiler.

The model is the one of the manuscript (Section "Machines"). A `k + 1`-tape machine has tapes `Fin (k + 1)`, each with
cells `0, 1, 2, …`, one head per tape, a finite set of states and a finite tape alphabet with a distinguished `blank`,
a left endmarker `marker` and two input symbols `bit0 = bit false`, `bit1 = bit true`. At the start every tape holds
`marker` in cell `0` and blanks elsewhere, except tape `0`, which holds the input in cells `1, …, n`; all heads are on
cell `0`. A transition reads the scanned symbols and the state, writes one symbol on every tape, moves every head by
`-1, 0, +1` and changes the state. The syntactic convention (field `legal`): no transition writes `marker` on a cell
that does not hold it, overwrites `marker`, or moves a head left while it scans `marker`. Hence cell `0` holds the
endmarker in every reachable configuration (`NTM.reach_marker`) and no head is ever asked to leave the tape on the left.

* `Cfg`: a configuration records the state, the absolute head positions (in `ℕ`) and the tape contents, which are
  blank outside a finite set of cells (field `finite`).
* `NTM.Step`, `NTM.Reach`, `NTM.Halted`: one-step semantics. A machine halts when no transition is possible.
* `AllWithin M x T`: no computation path from the initial configuration has `T + 1` steps (every maximal branch halts
  within `T` steps).
* `AccComp M x`: the halted accepting computation histories: lists of successive configurations (with their absolute
  head positions). `acc M x` is their number.
* `HaltsWithin` (deterministic machines), `PairHaltsWithin` (verifiers: `x` on tape `0`, the guess `w` on tape `1`).
* The classes `DTIMEIn`, `NTIMEIn`, `ParTIMEIn`, `UTIMEIn` with the manuscript's clock `C · max(f(n), 1)`, and
  `NTIMELinLog`, `coNTIMELinLog` with the manuscript's guess budget `⌊2 log₂ max(n, 2)⌋`.
-/

namespace StandardMTBridge
namespace Paper

/-- Head moves. -/
inductive Move
  | left
  | stay
  | right
  deriving DecidableEq

/-- The new head coordinate. (`left` at cell `0` is never asked for by a legal transition.) -/
def Move.apply : Move → ℕ → ℕ
  | .left, h => h - 1
  | .stay, h => h
  | .right, h => h + 1

/-- A configuration of a machine with tapes `Fin (k + 1)`: the state, the absolute position of every head, and the
contents of every tape, blank outside finitely many cells. -/
structure Cfg (k : ℕ) (Γ Q : Type) (blank : Γ) where
  q : Q
  head : Fin (k + 1) → ℕ
  tape : Fin (k + 1) → ℕ → Γ
  finite : ∀ i, ∃ B, ∀ n, B ≤ n → tape i n = blank

namespace Cfg

variable {k : ℕ} {Γ Q : Type} {blank : Γ}

theorem ext' {c d : Cfg k Γ Q blank} (hq : c.q = d.q) (hh : c.head = d.head) (ht : c.tape = d.tape) :
    c = d := by
  cases c; cases d; cases hq; cases hh; cases ht; rfl

/-- The scanned symbols. -/
def scan (c : Cfg k Γ Q blank) : Fin (k + 1) → Γ := fun i => c.tape i (c.head i)

/-- One transition: write on every tape, then move every head. -/
def apply (c : Cfg k Γ Q blank) (o : Q × (Fin (k + 1) → Γ) × (Fin (k + 1) → Move)) : Cfg k Γ Q blank where
  q := o.1
  head := fun i => (o.2.2 i).apply (c.head i)
  tape := fun i => Function.update (c.tape i) (c.head i) (o.2.1 i)
  finite := fun i => by
    obtain ⟨B, hB⟩ := c.finite i
    refine ⟨max B (c.head i + 1), fun n hn => ?_⟩
    have h1 : B ≤ n := le_trans (le_max_left _ _) hn
    have h2 : c.head i + 1 ≤ n := le_trans (le_max_right _ _) hn
    rw [Function.update_of_ne (by omega)]
    exact hB n h1

end Cfg

/-- The initial contents of a tape that holds the word `u`: the endmarker in cell `0`, the letters of `u` in cells
`1, …, |u|`, blanks elsewhere. -/
def inputTape {Γ : Type} (marker blank : Γ) (bit : Bool → Γ) (u : List Bool) : ℕ → Γ
  | 0 => marker
  | n + 1 => (u.map bit).getD n blank

theorem inputTape_finite {Γ : Type} (marker blank : Γ) (bit : Bool → Γ) (u : List Bool) :
    ∃ B, ∀ n, B ≤ n → inputTape marker blank bit u n = blank := by
  refine ⟨u.length + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show (u.map bit).getD m blank = blank
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

/-- A nondeterministic one-way endmarked multitape Turing machine with tapes `Fin (k + 1)`; tape `0` is the input
tape. `δ` lists the possible transitions for a state and the scanned symbols; the empty list means halt. -/
structure NTM where
  /-- The machine has `k + 1` tapes. -/
  k : ℕ
  Γ : Type
  [alphabetFinite : Fintype Γ]
  blank : Γ
  /-- The left endmarker. -/
  marker : Γ
  /-- The input symbols `bit0 = bit false`, `bit1 = bit true`. -/
  bit : Bool → Γ
  bit_injective : Function.Injective bit
  bit_ne_blank : ∀ b, bit b ≠ blank
  bit_ne_marker : ∀ b, bit b ≠ marker
  marker_ne_blank : marker ≠ blank
  Q : Type
  [stateFinite : Fintype Q]
  start : Q
  /-- The possible transitions: next state, symbol written on each tape, move of each head. `[]`: halt. -/
  δ : Q → (Fin (k + 1) → Γ) → List (Q × (Fin (k + 1) → Γ) × (Fin (k + 1) → Move))
  accept : Q → Bool
  /-- No transition writes the endmarker on another symbol, overwrites the endmarker, or moves a head left while it
  scans the endmarker. -/
  legal : ∀ q s o, o ∈ δ q s → ∀ i, (o.2.1 i = marker ↔ s i = marker) ∧ (s i = marker → o.2.2 i ≠ Move.left)

attribute [instance] NTM.alphabetFinite NTM.stateFinite

namespace NTM

variable (M : NTM)

/-- The input symbol `0`. -/
def bit0 : M.Γ := M.bit false

/-- The input symbol `1`. -/
def bit1 : M.Γ := M.bit true

theorem bit0_ne_bit1 : M.bit0 ≠ M.bit1 := fun h => absurd (M.bit_injective h) (by decide)

/-- The configurations of `M`. -/
abbrev Conf : Type := Cfg M.k M.Γ M.Q M.blank

/-- `c'` follows from `c` by one of the possible transitions. -/
def Step (c c' : M.Conf) : Prop := ∃ o ∈ M.δ c.q c.scan, c.apply o = c'

/-- `c` is halted: no transition is possible. -/
def Halted (c : M.Conf) : Prop := M.δ c.q c.scan = []

/-- `M.Reach c t c'`: some computation leads from `c` to `c'` in exactly `t` steps. -/
def Reach : M.Conf → ℕ → M.Conf → Prop
  | c, 0, c' => c' = c
  | c, t + 1, c' => ∃ c₁, M.Step c c₁ ∧ Reach c₁ t c'

/-- The initial configuration with the word `inp i` on tape `i`: all heads on cell `0`. -/
def initWith (inp : Fin (M.k + 1) → List Bool) : M.Conf where
  q := M.start
  head := fun _ => 0
  tape := fun i => inputTape M.marker M.blank M.bit (inp i)
  finite := fun i => inputTape_finite M.marker M.blank M.bit (inp i)

/-- The initial configuration on input `x`: `x` on tape `0`, all other tapes empty. -/
def init (x : List Bool) : M.Conf := M.initWith fun i => if i = 0 then x else []

/-- The initial configuration of a verifier: `x` on tape `0`, the guess `w` on tape `1`, all other tapes empty. -/
def initPair (x w : List Bool) : M.Conf :=
  M.initWith fun i => if i = 0 then x else if (i : ℕ) = 1 then w else []

/-- `M.Chain c cs`: `cs` lists the successive configurations of a computation that starts in `c`. -/
def Chain : M.Conf → List M.Conf → Prop
  | _, [] => True
  | c, c' :: cs => M.Step c c' ∧ Chain c' cs

/-- The last configuration of the history `c, cs`. -/
def last : M.Conf → List M.Conf → M.Conf
  | c, [] => c
  | _, c' :: cs => last c' cs

end NTM

/-- A deterministic one-way endmarked multitape Turing machine: at most one transition for each state and scanned
tuple; `none` means halt. -/
structure DTM where
  /-- The machine has `k + 1` tapes. -/
  k : ℕ
  Γ : Type
  [alphabetFinite : Fintype Γ]
  blank : Γ
  /-- The left endmarker. -/
  marker : Γ
  /-- The input symbols `bit0 = bit false`, `bit1 = bit true`. -/
  bit : Bool → Γ
  bit_injective : Function.Injective bit
  bit_ne_blank : ∀ b, bit b ≠ blank
  bit_ne_marker : ∀ b, bit b ≠ marker
  marker_ne_blank : marker ≠ blank
  Q : Type
  [stateFinite : Fintype Q]
  start : Q
  /-- `none`: halt. Otherwise: next state, symbol written on each tape, move of each head. -/
  δ : Q → (Fin (k + 1) → Γ) → Option (Q × (Fin (k + 1) → Γ) × (Fin (k + 1) → Move))
  accept : Q → Bool
  /-- The syntactic convention on the endmarker (as for `NTM`). -/
  legal : ∀ q s o, δ q s = some o → ∀ i, (o.2.1 i = marker ↔ s i = marker) ∧ (s i = marker → o.2.2 i ≠ Move.left)

attribute [instance] DTM.alphabetFinite DTM.stateFinite

/-- A deterministic machine as a nondeterministic one (its transition, if any, as a list). -/
def DTM.toNTM (M : DTM) : NTM where
  k := M.k
  Γ := M.Γ
  blank := M.blank
  marker := M.marker
  bit := M.bit
  bit_injective := M.bit_injective
  bit_ne_blank := M.bit_ne_blank
  bit_ne_marker := M.bit_ne_marker
  marker_ne_blank := M.marker_ne_blank
  Q := M.Q
  start := M.start
  δ := fun q s => (M.δ q s).toList
  accept := M.accept
  legal := fun q s o ho => M.legal q s o (by simpa using ho)

/-- A verifier: a deterministic machine with at least two tapes. Tape `0` holds the input `x`, tape `1` the guess. -/
structure Verifier extends DTM where
  two_tapes : 1 ≤ k

/-! ## Clocks and computations -/

/-- The deterministic machine `M` halts on `x` after at most `T` steps, and its final state answers `b`. -/
def HaltsWithin (M : DTM) (x : List Bool) (b : Bool) (T : ℕ) : Prop :=
  ∃ t ≤ T, ∃ c : M.toNTM.Conf, M.toNTM.Reach (M.toNTM.init x) t c ∧ M.toNTM.Halted c ∧ M.accept c.q = b

/-- The verifier `P`, with `x` on tape `0` and `w` on tape `1`, halts after at most `T` steps and answers `b`. -/
def PairHaltsWithin (P : Verifier) (x w : List Bool) (b : Bool) (T : ℕ) : Prop :=
  ∃ t ≤ T, ∃ c : P.toNTM.Conf,
    P.toNTM.Reach (P.toNTM.initPair x w) t c ∧ P.toNTM.Halted c ∧ P.accept c.q = b

/-- Every maximal branch of the computation tree on `x` halts within `T` steps: no computation path has `T + 1`
steps. -/
def AllWithin (M : NTM) (x : List Bool) (T : ℕ) : Prop := ∀ c, ¬ M.Reach (M.init x) (T + 1) c

/-- The accepting computations on `x`: the histories (lists of successive configurations, each with its absolute head
positions) that start after the initial configuration and end in a halted configuration whose state accepts. -/
abbrev AccComp (M : NTM) (x : List Bool) : Type :=
  {cs : List M.Conf // M.Chain (M.init x) cs ∧ M.Halted (M.last (M.init x) cs) ∧
    M.accept (M.last (M.init x) cs).q = true}

/-- `acc(M, x)`: the number of accepting computations. -/
noncomputable def acc (M : NTM) (x : List Bool) : ℕ := Nat.card (AccComp M x)

/-! ## Classes (manuscript, Definition "Classes") -/

/-- The manuscript's guess budget `⌊2 log₂ max(n, 2)⌋` ("in guess budgets, `log n` means `log max(n, 2)`"). -/
def guessLen (n : ℕ) : ℕ := Nat.log 2 (max n 2 ^ 2)

/-- `DTIME(f)`: decided by a deterministic machine that halts within `C · max(f(n), 1)` steps. -/
def DTIMEIn (L : List Bool → Bool) (f : ℕ → ℝ) : Prop :=
  ∃ (M : DTM) (C : ℝ), ∀ x : List Bool,
    ∃ T : ℕ, (T : ℝ) ≤ C * max (f x.length) 1 ∧ HaltsWithin M x (L x) T

/-- `NTIME(f)`: some NTM runs in time `C · max(f(n), 1)` (every branch) and `x ∈ L` iff it has an accepting
computation on `x`. -/
def NTIMEIn (L : List Bool → Bool) (f : ℕ → ℝ) : Prop :=
  ∃ (M : NTM) (C : ℝ), ∀ x : List Bool, ∃ T : ℕ, (T : ℝ) ≤ C * max (f x.length) 1 ∧
    AllWithin M x T ∧ (L x = true ↔ Nonempty (AccComp M x))

/-- `⊕TIME(f)`: some NTM runs in time `C · max(f(n), 1)` and `x ∈ L` iff `acc(M, x)` is odd. -/
def ParTIMEIn (L : List Bool → Bool) (f : ℕ → ℝ) : Prop :=
  ∃ (M : NTM) (C : ℝ), ∀ x : List Bool, ∃ T : ℕ, (T : ℝ) ≤ C * max (f x.length) 1 ∧
    AllWithin M x T ∧ (L x = true ↔ Odd (acc M x))

/-- `UTIME(f)`: some NTM runs in time `C · max(f(n), 1)`, has `acc(M, x) ≤ 1` on every input, and `x ∈ L` iff
`acc(M, x) = 1`. -/
def UTIMEIn (L : List Bool → Bool) (f : ℕ → ℝ) : Prop :=
  ∃ (M : NTM) (C : ℝ), ∀ x : List Bool, ∃ T : ℕ, (T : ℝ) ≤ C * max (f x.length) 1 ∧
    AllWithin M x T ∧ acc M x ≤ 1 ∧ (L x = true ↔ acc M x = 1)

/-- `NTIME[n; ⌊2 log n⌋]`: a verifier `P` and a number `c` such that `P`, given `x` on tape `0` and any guess `w` of
length `guessLen |x|` on tape `1`, halts within `c · max(|x|, 1)` steps, and `x ∈ L` iff some such guess is accepted. -/
def NTIMELinLog (L : List Bool → Bool) : Prop :=
  ∃ (P : Verifier) (c : ℕ), ∀ x : List Bool,
    (∀ w : List Bool, w.length = guessLen x.length →
      ∃ b, PairHaltsWithin P x w b (c * max x.length 1)) ∧
    (L x = true ↔ ∃ w : List Bool, w.length = guessLen x.length ∧
      PairHaltsWithin P x w true (c * max x.length 1))

/-- `coNTIME[n; ⌊2 log n⌋]`: the same with "every guess is accepted". -/
def coNTIMELinLog (L : List Bool → Bool) : Prop :=
  ∃ (P : Verifier) (c : ℕ), ∀ x : List Bool,
    (∀ w : List Bool, w.length = guessLen x.length →
      ∃ b, PairHaltsWithin P x w b (c * max x.length 1)) ∧
    (L x = true ↔ ∀ w : List Bool, w.length = guessLen x.length →
      PairHaltsWithin P x w true (c * max x.length 1))

/-! ## The endmarker stays in cell `0` -/

namespace NTM

variable (M : NTM)

theorem step_marker {c c' : M.Conf} (hc : ∀ i, c.tape i 0 = M.marker) (h : M.Step c c') :
    ∀ i, c'.tape i 0 = M.marker := by
  obtain ⟨o, ho, rfl⟩ := h
  intro i
  show Function.update (c.tape i) (c.head i) (o.2.1 i) 0 = M.marker
  by_cases h0 : c.head i = 0
  · rw [h0, Function.update_self]
    exact ((M.legal _ _ o ho i).1).2 (by show c.tape i (c.head i) = M.marker; rw [h0]; exact hc i)
  · rw [Function.update_of_ne (fun h => h0 h.symm)]
    exact hc i

/-- Cell `0` of every tape holds the endmarker in every configuration reachable from an initial one. -/
theorem reach_marker : ∀ {t : ℕ} {c c' : M.Conf}, (∀ i, c.tape i 0 = M.marker) → M.Reach c t c' →
    ∀ i, c'.tape i 0 = M.marker
  | 0, _, _, hc, h => by
    have h0 : _ = _ := h
    rw [h0]
    exact hc
  | _ + 1, _, _, hc, ⟨_, hs, hr⟩ => reach_marker (M.step_marker hc hs) hr

theorem initWith_marker (inp : Fin (M.k + 1) → List Bool) (i : Fin (M.k + 1)) :
    (M.initWith inp).tape i 0 = M.marker := rfl

end NTM

end Paper
end StandardMTBridge
