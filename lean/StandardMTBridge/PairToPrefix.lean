import StandardMTBridge.DeterministicBridge

/-!
# Guess layout: a two-tape (pair) verifier of the textbook model, run on the prefix encoding

The `C1Challenge` verifier input is `withGuess w x`: each guess bit `b` as the pair `true, b`, then `false`, then `x`,
all on the input tape. The set-up program `boot3` of the compiled two-way machine

* writes an endmarker on every tape except the input tape and steps right on the guess tape (`s0`);
* peels the pairs: at `true` it steps right, copies the next symbol onto the guess tape and steps right on both
  (`peel`, `peel1`);
* at the delimiter `false` it overwrites the delimiter with the endmarker: the rest of the input tape is now exactly
  `⊢ x`, and the cells to its left are never visited again (`peel`);
* rewinds the guess tape to its endmarker (`rew`).

It takes `3 |w| + 3` steps and creates no branching. Then the table of the verifier is run (`p2l`).
-/

namespace StandardMTBridge

open C1Challenge Turing

attribute [local instance] blankInhabited

/-! ## Lists and tapes -/

theorem withGuess_cons (b : Bool) (w x : List Bool) : withGuess (b :: w) x = true :: b :: withGuess w x := rfl

theorem withGuess_nil (x : List Bool) : withGuess [] x = false :: x := rfl

theorem withGuess_length (w x : List Bool) : (withGuess w x).length = 2 * w.length + 1 + x.length := by
  induction w with
  | nil => simp [withGuess_nil]; omega
  | cons b w ih => rw [withGuess_cons]; simp [ih]; omega

theorem inputTape_snoc {Γ : Type} (marker blank : Γ) (bit : Bool → Γ) (v : List Bool) (b : Bool) :
    Function.update (Paper.inputTape marker blank bit v) (v.length + 1) (bit b) =
      Paper.inputTape marker blank bit (v ++ [b]) := by
  funext n
  cases n with
  | zero => rw [Function.update_of_ne (by omega)]; rfl
  | succ j =>
    show Function.update (Paper.inputTape marker blank bit v) (v.length + 1) (bit b) (j + 1) =
      ((v ++ [b]).map bit).getD j blank
    by_cases hj : j = v.length
    · subst hj
      rw [Function.update_self, List.map_append, List.getD_append_right _ _ _ _ (by simp)]
      simp
    · rw [Function.update_of_ne (by omega)]
      show (v.map bit).getD j blank = _
      rw [List.map_append]
      rcases Nat.lt_or_ge j v.length with hlt | hge
      · rw [List.getD_append _ _ _ _ (by simpa using hlt)]
      · rw [List.getD_append_right _ _ _ _ (by simpa using hge)]
        have h1 : j - (v.map bit).length ≠ 0 := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none (by simp; omega)]

theorem inputTape_succ_ne_marker {Γ : Type} {marker blank : Γ} {bit : Bool → Γ}
    (h1 : ∀ b, bit b ≠ marker) (h2 : marker ≠ blank) (u : List Bool) (n : ℕ) :
    Paper.inputTape marker blank bit u (n + 1) ≠ marker := by
  show (u.map bit).getD n blank ≠ marker
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[n]? with
  | none => exact fun h => h2 h.symm
  | some b => exact h1 b

theorem TR.dropN {Γ : Type} [Inhabited Γ] {T : Tape Γ} {h : ℕ} {f : ℕ → Γ} (m : ℕ) (hT : TR T (h + m) f) :
    TR T h (fun n => f (n + m)) := by
  intro n
  have := hT (n + m)
  have he : ((n + m : ℕ) : ℤ) - ((h + m : ℕ) : ℤ) = (n : ℤ) - h := by push_cast; ring
  rwa [he] at this

theorem headMove_stay_write_self {Γ : Type} [Inhabited Γ] (T : Tape Γ) :
    HeadMove.stay.apply (T.write T.head) = T := by
  show T.write T.head = T
  exact Tape.write_self T

/-! ## The set-up program -/

/-- The states of the set-up program. -/
inductive B3
  | s0
  | peel
  | peel1
  | rew
  deriving DecidableEq

instance : Fintype B3 := ⟨{.s0, .peel, .peel1, .rew}, fun x => by cases x <;> simp⟩

section

variable (M : Paper.NTM) (g : Fin (M.k + 1))

open Classical in
/-- The set-up program; `g` is the guess tape. -/
noncomputable def boot3 : B3 → (Fin (M.k + 1) → M.Γ) →
    (B3 ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove)
  | .s0, s => (Sum.inl .peel, fun i => if i = 0 then s i else M.marker,
      fun i => if i = g then HeadMove.right else HeadMove.stay)
  | .peel, s =>
    if s 0 = M.bit true then
      (Sum.inl .peel1, s, fun i => if i = 0 then HeadMove.right else HeadMove.stay)
    else
      (Sum.inl .rew, fun i => if i = 0 then M.marker else s i,
        fun i => if i = g then HeadMove.left else HeadMove.stay)
  | .peel1, s => (Sum.inl .peel, fun i => if i = g then s 0 else s i,
      fun i => if i = 0 ∨ i = g then HeadMove.right else HeadMove.stay)
  | .rew, s =>
    if s g = M.marker then (Sum.inr M.start, s, fun _ => HeadMove.stay)
    else (Sum.inl .rew, s, fun i => if i = g then HeadMove.left else HeadMove.stay)

/-- The compiled two-way machine for a pair verifier. -/
noncomputable abbrev p2lV : NMachine := p2l M B3 B3.s0 (boot3 M g)

/-- The configurations of the compiled machine. -/
abbrev C3 : Type := Cfg (Fin (M.k + 1)) M.Γ (B3 ⊕ M.Q)

variable {M g}

/-- The scanned symbols (`NMachine.scanned`). -/
def cscan (d : C3 M) : Fin (M.k + 1) → M.Γ := fun i => (d.tapes i).head

/-- The effect of a transition value (`cnext`). -/
def cnext (d : C3 M) (o : (B3 ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove)) : C3 M :=
  ⟨o.1, fun i => (o.2.2 i).apply ((d.tapes i).write (o.2.1 i))⟩

theorem stay_write_scan (d : C3 M) (i : Fin (M.k + 1)) :
    HeadMove.stay.apply ((d.tapes i).write (cscan d i)) = d.tapes i :=
  headMove_stay_write_self _

/-- One set-up step. -/
theorem boot3_step {d : C3 M} {b : B3} (hq : d.q = Sum.inl b) :
    (lsys (p2lV M g)).Reach d 1 (cnext d (boot3 M g b (cscan d))) :=
  Sys.Reach.step (A := lsys (p2lV M g)) ((p2l_boot_en M B3 B3.s0 (boot3 M g) hq _).2 rfl)

variable (hg : g ≠ 0)
include hg

/-- Peeling the pairs of the remaining guess `u`; `v` is the part already copied. -/
theorem peel_loop (x : List Bool) : ∀ (u v : List Bool) (d : C3 M), d.q = Sum.inl B3.peel →
    TR (d.tapes 0) 0 (fun n => ((withGuess u x).map M.bit).getD n M.blank) →
    TR (d.tapes g) (v.length + 1) (Paper.inputTape M.marker M.blank M.bit v) →
    ∃ d' : C3 M, (lsys (p2lV M g)).Reach d (2 * u.length) d' ∧ d'.q = Sum.inl B3.peel ∧
      TR (d'.tapes 0) 0 (fun n => ((withGuess [] x).map M.bit).getD n M.blank) ∧
      TR (d'.tapes g) ((v ++ u).length + 1) (Paper.inputTape M.marker M.blank M.bit (v ++ u)) ∧
      ∀ i, i ≠ 0 → i ≠ g → d'.tapes i = d.tapes i
  | [], v, d, hq, h0, hgt => by
    refine ⟨d, Sys.Reach.refl _, hq, h0, ?_, fun _ _ _ => rfl⟩
    rw [List.append_nil]
    exact hgt
  | b :: u, v, d, hq, h0, hgt => by
    -- first step: the input head scans `true`
    have hs0 : cscan d 0 = M.bit true := h0.head
    have ho1 : boot3 M g B3.peel (cscan d) =
        (Sum.inl B3.peel1, cscan d, fun i => if i = 0 then HeadMove.right else HeadMove.stay) := by
      simp only [boot3, hs0, ↓reduceIte]
    have hr1 := boot3_step (g := g) hq
    rw [ho1] at hr1
    set d₁ : C3 M := cnext d (Sum.inl B3.peel1, cscan d,
      fun i => if i = 0 then HeadMove.right else HeadMove.stay) with hd₁
    have h10 : TR (d₁.tapes 0) 1 (fun n => ((withGuess (b :: u) x).map M.bit).getD n M.blank) := by
      have := h0.step (cscan d 0) HeadMove.right 1 (by simp [HeadMove.shift])
      have h' : d₁.tapes 0 = HeadMove.right.apply ((d.tapes 0).write (cscan d 0)) := by
        simp [hd₁, cnext]
      rw [h']
      refine this.congr fun n => ?_
      rw [hs0]
      by_cases hn : n = 0
      · subst hn; rfl
      · rw [Function.update_of_ne hn]
    have h1o : ∀ i, i ≠ 0 → d₁.tapes i = d.tapes i := by
      intro i hi
      have h' : d₁.tapes i = HeadMove.stay.apply ((d.tapes i).write (cscan d i)) := by
        simp [hd₁, cnext, hi]
      rw [h']
      exact stay_write_scan _ _
    -- second step: copy the guess bit
    have hs1 : cscan d₁ 0 = M.bit b := h10.head
    have hr2 := boot3_step (g := g) (d := d₁) (b := B3.peel1) rfl
    set d₂ : C3 M := cnext d₁ (boot3 M g B3.peel1 (cscan d₁)) with hd₂
    have h20 : TR (d₂.tapes 0) 0 (fun n => ((withGuess u x).map M.bit).getD n M.blank) := by
      have := h10.step (cscan d₁ 0) HeadMove.right 2 (by simp [HeadMove.shift])
      have h' : d₂.tapes 0 = HeadMove.right.apply ((d₁.tapes 0).write (cscan d₁ 0)) := by
        simp [hd₂, cnext, boot3, hg.symm]
      rw [h']
      have h2 := TR.dropN (h := 0) 2 this
      refine h2.congr fun n => ?_
      show Function.update (fun n => ((withGuess (b :: u) x).map M.bit).getD n M.blank) 1 (cscan d₁ 0) (n + 2) = _
      rw [Function.update_of_ne (by omega)]
      rfl
    have h2g : TR (d₂.tapes g) ((v ++ [b]).length + 1)
        (Paper.inputTape M.marker M.blank M.bit (v ++ [b])) := by
      have hgt' : TR (d₁.tapes g) (v.length + 1) (Paper.inputTape M.marker M.blank M.bit v) := by
        rw [h1o g hg]
        exact hgt
      have := hgt'.step (M.bit b) HeadMove.right (v.length + 2) (by simp [HeadMove.shift]; ring)
      have h' : d₂.tapes g = HeadMove.right.apply ((d₁.tapes g).write (M.bit b)) := by
        simp [hd₂, cnext, boot3, hs1]
      rw [h', List.length_append, List.length_singleton, ← inputTape_snoc]
      exact this
    have h2o : ∀ i, i ≠ 0 → i ≠ g → d₂.tapes i = d.tapes i := by
      intro i hi hig
      have h' : d₂.tapes i = HeadMove.stay.apply ((d₁.tapes i).write (cscan d₁ i)) := by
        simp [hd₂, cnext, boot3, hi, hig]
      rw [h', stay_write_scan]
      exact h1o i hi
    obtain ⟨d', hr, hq', h0', hg', ho'⟩ := peel_loop x u (v ++ [b]) d₂ rfl h20 h2g
    refine ⟨d', ?_, hq', h0', ?_, fun i hi hig => (ho' i hi hig).trans (h2o i hi hig)⟩
    · have he : 2 * (b :: u).length = 1 + 1 + 2 * u.length := by simp; omega
      rw [he]
      exact (hr1.trans hr2).trans hr
    · have he : v ++ [b] ++ u = v ++ b :: u := by simp
      rw [he] at hg'
      exact hg'

omit hg in
/-- Rewinding the guess tape to its endmarker. -/
theorem rew_loop (u : List Bool) : ∀ (h : ℕ) (d : C3 M), d.q = Sum.inl B3.rew →
    TR (d.tapes g) h (Paper.inputTape M.marker M.blank M.bit u) →
    ∃ d' : C3 M, (lsys (p2lV M g)).Reach d (h + 1) d' ∧ d'.q = Sum.inr M.start ∧
      TR (d'.tapes g) 0 (Paper.inputTape M.marker M.blank M.bit u) ∧ ∀ i, i ≠ g → d'.tapes i = d.tapes i
  | 0, d, hq, hT => by
    have hs : cscan d g = M.marker := hT.head
    have ho : boot3 M g B3.rew (cscan d) = (Sum.inr M.start, cscan d, fun _ => HeadMove.stay) := by
      simp only [boot3, hs, ↓reduceIte]
    have hr := boot3_step (g := g) hq
    rw [ho] at hr
    have hall : ∀ i, (cnext d (Sum.inr M.start, cscan d, fun _ => HeadMove.stay)).tapes i = d.tapes i :=
      fun i => stay_write_scan _ _
    refine ⟨_, hr, rfl, ?_, fun i _ => hall i⟩
    rw [hall g]
    exact hT
  | h + 1, d, hq, hT => by
    have hs : cscan d g ≠ M.marker := by
      rw [show cscan d g = _ from hT.head]
      exact inputTape_succ_ne_marker M.bit_ne_marker M.marker_ne_blank u h
    have ho : boot3 M g B3.rew (cscan d) =
        (Sum.inl B3.rew, cscan d, fun i => if i = g then HeadMove.left else HeadMove.stay) := by
      simp only [boot3, hs, ↓reduceIte]
    have hr := boot3_step (g := g) hq
    rw [ho] at hr
    set d₁ : C3 M := cnext d (Sum.inl B3.rew, cscan d,
      fun i => if i = g then HeadMove.left else HeadMove.stay) with hd₁
    have h1g : TR (d₁.tapes g) h (Paper.inputTape M.marker M.blank M.bit u) := by
      have := hT.step (cscan d g) HeadMove.left h (by simp [HeadMove.shift])
      have h' : d₁.tapes g = HeadMove.left.apply ((d.tapes g).write (cscan d g)) := by
        simp [hd₁, cnext]
      rw [h']
      refine this.congr fun n => ?_
      rw [show cscan d g = _ from hT.head, Function.update_eq_self]
    have h1o : ∀ i, i ≠ g → d₁.tapes i = d.tapes i := by
      intro i hi
      have h' : d₁.tapes i = HeadMove.stay.apply ((d.tapes i).write (cscan d i)) := by
        simp [hd₁, cnext, hi]
      rw [h']
      exact stay_write_scan _ _
    obtain ⟨d', hr', hq', hg', ho'⟩ := rew_loop u h d₁ rfl h1g
    refine ⟨d', ?_, hq', hg', fun i hi => (ho' i hi).trans (h1o i hi)⟩
    have he : h + 1 + 1 = 1 + (h + 1) := by omega
    rw [he]
    exact hr.trans hr'

/-- The whole set-up: from the initial configuration on `withGuess w x`, in `3 |w| + 3` steps, to a configuration
related to the initial configuration of the pair verifier on `(x, w)` (tape `0` holds `x`, tape `g` holds `w`). -/
theorem boot3_run (x w : List Bool) :
    ∃ d : C3 M, (lsys (p2lV M g)).Reach ((p2lV M g).init (withGuess w x)) (3 * w.length + 3) d ∧
      P2LRel M B3 (M.initWith fun i => if i = 0 then x else if i = g then w else []) d := by
  let d₀ : C3 M := (p2lV M g).init (withGuess w x)
  have ht0 : ∀ i, d₀.tapes i = Tape.mk₁ ((if i = 0 then withGuess w x else []).map M.bit) :=
    p2l_init_tapes M B3 B3.s0 (boot3 M g) (withGuess w x)
  -- `s0`
  have hr0 := boot3_step (g := g) (d := d₀) (b := B3.s0) rfl
  set d₁ : C3 M := cnext d₀ (boot3 M g B3.s0 (cscan d₀)) with hd₁
  have h10 : TR (d₁.tapes 0) 0 (fun n => ((withGuess w x).map M.bit).getD n M.blank) := by
    have h' : d₁.tapes 0 = HeadMove.stay.apply ((d₀.tapes 0).write (cscan d₀ 0)) := by
      simp [hd₁, cnext, boot3, hg.symm]
    have ht00 : d₀.tapes 0 = Tape.mk₁ ((withGuess w x).map M.bit) := by
      rw [ht0 0]
      simp only [↓reduceIte]
    rw [h', stay_write_scan, ht00]
    exact (TR.mk₁ ((withGuess w x).map M.bit)).congr fun n => rfl
  have hblank : ∀ i, i ≠ 0 → TR (d₀.tapes i) 0 (fun _ => M.blank) := by
    intro i hi
    have hti : d₀.tapes i = Tape.mk₁ [] := by rw [ht0 i]; simp [hi]
    rw [hti]
    exact (TR.mk₁ ([] : List M.Γ)).congr fun n => rfl
  have h1g : TR (d₁.tapes g) (([] : List Bool).length + 1) (Paper.inputTape M.marker M.blank M.bit []) := by
    have := (hblank g hg).step M.marker HeadMove.right 1 (by simp [HeadMove.shift])
    have h' : d₁.tapes g = HeadMove.right.apply ((d₀.tapes g).write M.marker) := by
      simp [hd₁, cnext, boot3, hg]
    rw [h']
    refine this.congr fun n => ?_
    cases n <;> rfl
  have h1o : ∀ i, i ≠ 0 → i ≠ g → TR (d₁.tapes i) 0 (Paper.inputTape M.marker M.blank M.bit []) := by
    intro i hi hig
    have := (hblank i hi).step M.marker HeadMove.stay 0 (by simp [HeadMove.shift])
    have h' : d₁.tapes i = HeadMove.stay.apply ((d₀.tapes i).write M.marker) := by
      simp [hd₁, cnext, boot3, hi, hig]
    rw [h']
    refine this.congr fun n => ?_
    cases n <;> rfl
  -- the pairs
  obtain ⟨d₂, hr2, hq2, h20, h2g, h2o⟩ := peel_loop hg x w [] d₁ rfl h10 h1g
  rw [List.nil_append] at h2g
  -- the delimiter
  have hs2 : cscan d₂ 0 = M.bit false := h20.head
  have hne : ¬ (cscan d₂ 0 = M.bit true) := by
    rw [hs2]
    exact fun h => absurd (M.bit_injective h) (by decide)
  have ho3 : boot3 M g B3.peel (cscan d₂) =
      (Sum.inl B3.rew, fun i => if i = 0 then M.marker else cscan d₂ i,
        fun i => if i = g then HeadMove.left else HeadMove.stay) := by
    simp only [boot3, hne, ↓reduceIte]
  have hr3 := boot3_step (g := g) hq2
  rw [ho3] at hr3
  set d₃ : C3 M := cnext d₂ (Sum.inl B3.rew, fun i => if i = 0 then M.marker else cscan d₂ i,
    fun i => if i = g then HeadMove.left else HeadMove.stay) with hd₃
  have h30 : TR (d₃.tapes 0) 0 (Paper.inputTape M.marker M.blank M.bit x) := by
    have := h20.step M.marker HeadMove.stay 0 (by simp [HeadMove.shift])
    have h' : d₃.tapes 0 = HeadMove.stay.apply ((d₂.tapes 0).write M.marker) := by
      simp [hd₃, cnext, hg.symm]
    rw [h']
    refine this.congr fun n => ?_
    cases n with
    | zero => rfl
    | succ j =>
      rw [Function.update_of_ne (by omega)]
      rfl
  have h3g : TR (d₃.tapes g) w.length (Paper.inputTape M.marker M.blank M.bit w) := by
    have := h2g.step (cscan d₂ g) HeadMove.left w.length (by simp [HeadMove.shift])
    have h' : d₃.tapes g = HeadMove.left.apply ((d₂.tapes g).write (cscan d₂ g)) := by
      simp [hd₃, cnext, hg]
    rw [h']
    refine this.congr fun n => ?_
    rw [show cscan d₂ g = _ from h2g.head, Function.update_eq_self]
  have h3o : ∀ i, i ≠ 0 → i ≠ g → d₃.tapes i = d₂.tapes i := by
    intro i hi hig
    have h' : d₃.tapes i = HeadMove.stay.apply ((d₂.tapes i).write (cscan d₂ i)) := by
      simp [hd₃, cnext, hi, hig]
    rw [h']
    exact stay_write_scan _ _
  -- the rewind
  obtain ⟨d₄, hr4, hq4, h4g, h4o⟩ := rew_loop w w.length d₃ rfl h3g
  refine ⟨d₄, ?_, hq4, M.initWith_marker _, fun i => ?_⟩
  · have he : 3 * w.length + 3 = 1 + 2 * w.length + 1 + (w.length + 1) := by omega
    rw [he]
    exact ((hr0.trans hr2).trans hr3).trans hr4
  · show TR (d₄.tapes i) 0 (Paper.inputTape M.marker M.blank M.bit
      (if i = 0 then x else if i = g then w else []))
    by_cases hi : i = 0
    · subst hi
      rw [h4o 0 hg.symm]
      simpa using h30
    · by_cases hig : i = g
      · subst hig
        simpa [hi] using h4g
      · rw [h4o i hig, h3o i hi hig, h2o i hi hig]
        simpa [hi, hig] using h1o i hi hig

end

end StandardMTBridge
