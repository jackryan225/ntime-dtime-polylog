import C1Challenge.UTime
import C1Challenge.C1UGuards
import StandardMTBridge.Sys

/-!
# The `C1Challenge` model as a labelled transition system, and tapes with absolute coordinates

* `lsys V`: the configurations of an `NMachine`, labelled by transition values; its runs are `NMachine.Run`, so its
  halted accepting runs are `NMachine.AccComp` (`accCompEquivL`).
* `clock`, `leanAllWithin`: the clock of the bridge.
* `detOf`: an `NMachine` with at most one transition everywhere, as a `Machine`.
* `TR T h f`: the two-way tape `T` shows the one-way tape contents `f` with its head on cell `h`. This is the
  absolute-position refinement of a head-relative Mathlib tape; cells left of cell `0` are not constrained.
-/

namespace StandardMTBridge

open C1Challenge Turing

/-- The clock of the bridge: constant cost per step and linear set-up. -/
def clock (a n t : ℕ) : ℕ := a * (t + n + 1)

/-- No computation of `M` on `x` has `t + 1` steps (the clock of `NTIMEIn`, `ParTIMEIn`, `UTIMEIn`). -/
def leanAllWithin (M : NMachine) (x : List Bool) (t : ℕ) : Prop :=
  ∀ c, ¬ M.Reach (M.init x) (t + 1) c

/-- An `NMachine` labelled by its transition values. -/
abbrev lsys (V : NMachine) : Sys where
  S := Cfg V.K V.Γ V.Q
  Λ := V.Q × (V.K → V.Γ) × (V.K → HeadMove)
  en := fun c o => o ∈ V.code c.q (V.scanned c)
  ap := fun c o => V.apply c o

section

variable (V : NMachine)

theorem lsys_run : ∀ (os : List (V.Q × (V.K → V.Γ) × (V.K → HeadMove))) (c : Cfg V.K V.Γ V.Q),
    (lsys V).Run c os ↔ V.Run c os
  | [], _ => Iff.rfl
  | o :: os, c => and_congr Iff.rfl (lsys_run os (V.apply c o))

theorem lsys_after : ∀ (os : List (V.Q × (V.K → V.Γ) × (V.K → HeadMove))) (c : Cfg V.K V.Γ V.Q),
    (lsys V).after c os = V.after c os
  | [], _ => rfl
  | o :: os, c => lsys_after os (V.apply c o)

theorem lsys_halted (c : Cfg V.K V.Γ V.Q) : (lsys V).Halted c ↔ V.Halted c :=
  (List.eq_nil_iff_forall_not_mem (l := V.code c.q (V.scanned c))).symm

theorem lsys_reach (t : ℕ) (c c' : Cfg V.K V.Γ V.Q) : (lsys V).Reach c t c' ↔ V.Reach c t c' := by
  constructor
  · rintro ⟨os, hr, hl, ha⟩
    have h := C1UGuards.run_reach V os c ((lsys_run V os c).1 hr)
    rw [hl, ← lsys_after, ha] at h
    exact h
  · intro h
    obtain ⟨os, hr, hl, ha⟩ := C1UGuards.reach_run V t c c' h
    exact ⟨os, (lsys_run V os c).2 hr, hl, (lsys_after V os c).trans ha⟩

/-- The accepting computations of `C1Challenge` are the halted accepting runs of `lsys`. -/
def accCompEquivL (x : List Bool) :
    V.AccComp x ≃ (lsys V).AccRun (fun c => V.accept c.q = true) (V.init x) :=
  Equiv.subtypeEquivRight fun os => by
    rw [lsys_run, lsys_after, lsys_halted]

theorem leanAllWithin_iff (x : List Bool) (T : ℕ) :
    leanAllWithin V x T ↔ ∀ c, ¬ (lsys V).Reach (V.init x) (T + 1) c :=
  forall_congr' fun c => not_congr (lsys_reach V (T + 1) (V.init x) c).symm

/-- `x` is accepted in the sense of `NTIMEIn` iff there is an accepting computation. -/
theorem accepts_iff_nonempty (x : List Bool) :
    (∃ t c, V.Reach (V.init x) t c ∧ V.Halted c ∧ V.accept c.q = true) ↔ Nonempty (V.AccComp x) := by
  constructor
  · rintro ⟨t, c, hr, hh, ha⟩
    obtain ⟨os, hos, -, hc⟩ := C1UGuards.reach_run V t _ c hr
    exact ⟨⟨os, hos, by rw [hc]; exact hh, by rw [hc]; exact ha⟩⟩
  · rintro ⟨⟨os, hos, hh, ha⟩⟩
    exact ⟨os.length, V.after (V.init x) os, C1UGuards.run_reach V os _ hos, hh, ha⟩

end

/-! ## Deterministic machines -/

open NTimeGuards in
theorem haltsWithin_iff (D : Machine) (x : List Bool) (b : Bool) (T : ℕ) :
    HaltsWithin D x b T ↔ ∃ t ≤ T, ∃ c : Cfg D.K D.Γ D.Q,
      (lsys (toN D)).Reach ((toN D).init x) t c ∧ (lsys (toN D)).Halted c ∧ D.accept c.q = b := by
  constructor
  · rintro ⟨t, ht, c, hc, hs, hb⟩
    exact ⟨t, ht, c, (lsys_reach (toN D) t _ c).2 ((reach_toN D t (D.init x) c).2 hc),
      (lsys_halted (toN D) c).2 ((halted_toN D c).2 hs), hb⟩
  · rintro ⟨t, ht, c, hc, hs, hb⟩
    exact ⟨t, ht, c, (reach_toN D t (D.init x) c).1 ((lsys_reach (toN D) t _ c).1 hc),
      (halted_toN D c).1 ((lsys_halted (toN D) c).1 hs), hb⟩

theorem haltsWithin_mono {D : Machine} {x : List Bool} {b : Bool} {T T' : ℕ}
    (h : HaltsWithin D x b T) (hle : T ≤ T') : HaltsWithin D x b T' := by
  obtain ⟨t, ht, r⟩ := h
  exact ⟨t, le_trans ht hle, r⟩

/-- An `NMachine` with at most one transition for each state and scanned tuple, as a deterministic `Machine`. -/
def detOf (V : NMachine) : Machine where
  K := V.K
  inputTape := V.inputTape
  Γ := V.Γ
  Q := V.Q
  initialState := V.initialState
  inputSymbol := V.inputSymbol
  input_injective := V.input_injective
  input_ne_blank := V.input_ne_blank
  code := fun q s => (V.code q s).head?
  accept := V.accept

theorem mem_head?_toList' {α : Type} {l : List α} (h : l.length ≤ 1) (a : α) :
    a ∈ l.head?.toList ↔ a ∈ l := by
  match l, h with
  | [], _ => simp
  | [b], _ => simp
  | _ :: _ :: _, h => simp at h

open NTimeGuards in
theorem reach_detOf {V : NMachine} (h : ∀ q s, (V.code q s).length ≤ 1) {c c' : Cfg V.K V.Γ V.Q} {t : ℕ} :
    (lsys (toN (detOf V))).Reach c t c' ↔ (lsys V).Reach c t c' :=
  Sys.reach_congr (S := Cfg V.K V.Γ V.Q) (Λ := V.Q × (V.K → V.Γ) × (V.K → HeadMove))
    (en₁ := fun c o => o ∈ ((V.code c.q (V.scanned c)).head?).toList)
    (en₂ := fun c o => o ∈ V.code c.q (V.scanned c))
    (ap := fun c o => V.apply c o) (fun _ o => mem_head?_toList' (h _ _) o)

open NTimeGuards in
theorem halted_detOf {V : NMachine} (h : ∀ q s, (V.code q s).length ≤ 1) {c : Cfg V.K V.Γ V.Q} :
    (lsys (toN (detOf V))).Halted c ↔ (lsys V).Halted c :=
  Sys.halted_congr (S := Cfg V.K V.Γ V.Q) (Λ := V.Q × (V.K → V.Γ) × (V.K → HeadMove))
    (en₁ := fun c o => o ∈ ((V.code c.q (V.scanned c)).head?).toList)
    (en₂ := fun c o => o ∈ V.code c.q (V.scanned c))
    (ap := fun c o => V.apply c o) (fun _ o => mem_head?_toList' (h _ _) o)

/-- A halting computation of `V` (with at most one transition everywhere) is one of `detOf V`. -/
theorem haltsWithin_detOf {V : NMachine} (h : ∀ q s, (V.code q s).length ≤ 1) {x : List Bool} {b : Bool}
    {t : ℕ} {c : Cfg V.K V.Γ V.Q} (hr : (lsys V).Reach (V.init x) t c) (hh : (lsys V).Halted c)
    (hb : V.accept c.q = b) : HaltsWithin (detOf V) x b t :=
  (haltsWithin_iff (detOf V) x b t).2 ⟨t, le_rfl, c, (reach_detOf h).2 hr, (halted_detOf h).2 hh, hb⟩

/-! ## Tapes -/

section Tape

variable {Γ : Type} [Inhabited Γ]

theorem nth_mk₁_nat (l : List Γ) (n : ℕ) : (Tape.mk₁ l).nth (n : ℤ) = l.getD n default := by
  simp [Tape.mk₁, Tape.mk₂, ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem nth_mk₁_neg (l : List Γ) (n : ℕ) : (Tape.mk₁ l).nth (Int.negSucc n) = default := by
  show (Tape.mk₁ l).left.nth n = default
  simp [Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.nth_mk]

/-- The shift of the head coordinate by a move. -/
def HeadMove.shift : HeadMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

theorem nth_apply_write (T : Tape Γ) (a : Γ) (m : HeadMove) (z : ℤ) :
    (m.apply (T.write a)).nth z = if z + HeadMove.shift m = 0 then a else T.nth (z + HeadMove.shift m) := by
  cases m
  · show ((T.write a).move Dir.left).nth z = _
    rw [Tape.move_left_nth, Tape.write_nth]
    rfl
  · show (T.write a).nth z = _
    rw [Tape.write_nth]
    simp [HeadMove.shift]
  · show ((T.write a).move Dir.right).nth z = _
    rw [Tape.move_right_nth, Tape.write_nth]
    rfl

/-- `TR T h f`: the two-way tape `T` shows the one-way tape `f` (cells `0, 1, …`) with its head on cell `h`. -/
def TR (T : Tape Γ) (h : ℕ) (f : ℕ → Γ) : Prop := ∀ n : ℕ, T.nth ((n : ℤ) - h) = f n

theorem TR.head {T : Tape Γ} {h : ℕ} {f : ℕ → Γ} (hT : TR T h f) : T.head = f h := by
  have := hT h
  rwa [sub_self, Tape.nth_zero] at this

/-- Write and move, with the head coordinate changing by `d`. -/
theorem TR.step {T : Tape Γ} {h : ℕ} {f : ℕ → Γ} (hT : TR T h f) (a : Γ) (m : HeadMove) (h' : ℕ)
    (hh : (h' : ℤ) = h + HeadMove.shift m) : TR (m.apply (T.write a)) h' (Function.update f h a) := by
  intro n
  rw [nth_apply_write]
  have he : (n : ℤ) - h' + HeadMove.shift m = (n : ℤ) - h := by omega
  rw [he]
  by_cases hn : n = h
  · subst hn
    simp
  · have hz : ¬ ((n : ℤ) - h = 0) := by omega
    simp only [hz, ↓reduceIte, Function.update_of_ne hn]
    exact hT n

/-- Forget cell `0`: the cells from `1` on, with the head one cell further left. -/
theorem TR.drop {T : Tape Γ} {h : ℕ} {f : ℕ → Γ} (hT : TR T (h + 1) f) : TR T h (fun n => f (n + 1)) := by
  intro n
  have := hT (n + 1)
  have he : ((n + 1 : ℕ) : ℤ) - ((h + 1 : ℕ) : ℤ) = (n : ℤ) - h := by push_cast; ring
  rwa [he] at this

theorem TR.mk₁ (l : List Γ) : TR (Tape.mk₁ l) 0 (fun n => l.getD n default) := by
  intro n
  simp only [Nat.cast_zero, sub_zero]
  exact nth_mk₁_nat l n

theorem TR.congr {T : Tape Γ} {h : ℕ} {f g : ℕ → Γ} (hT : TR T h f) (hfg : ∀ n, f n = g n) : TR T h g :=
  fun n => (hT n).trans (hfg n)

end Tape

end StandardMTBridge
