import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Labelled transition systems and step bisimulations

Both machine models of the bridge are viewed as labelled transition systems with a total successor function:
`en s l` says that the label `l` (a transition) is enabled in the state `s` (a configuration) and `ap s l` is the
state it leads to. A `Bisim A B` relates the states of two systems so that enabled labels correspond one to one. It
gives, for related states, an equivalence of the halted accepting runs (`Bisim.accEquiv`) and the transfer of
reachability in both directions (`Bisim.reach_fwd`, `Bisim.reach_bwd`). `DetReach` is a forced prefix (the
deterministic set-up phase of a compiled machine): it changes neither the accepting runs (`DetReach.accEquiv`) nor,
up to its length, reachability.
-/

namespace StandardMTBridge

/-- A labelled transition system with a total successor function. -/
structure Sys where
  /-- States. -/
  S : Type
  /-- Labels. -/
  Λ : Type
  /-- `en s l`: the label `l` is enabled in `s`. -/
  en : S → Λ → Prop
  /-- The state reached by the label `l`. -/
  ap : S → Λ → S

namespace Sys

variable (A : Sys)

/-- The labels `ls` can be taken one after the other from `s`. -/
def Run : A.S → List A.Λ → Prop
  | _, [] => True
  | s, l :: ls => A.en s l ∧ Run (A.ap s l) ls

/-- The state after the labels `ls`. -/
def after : A.S → List A.Λ → A.S
  | s, [] => s
  | s, l :: ls => after (A.ap s l) ls

/-- No label is enabled. -/
def Halted (s : A.S) : Prop := ∀ l, ¬ A.en s l

/-- Some run of exactly `t` labels leads from `s` to `s'`. -/
def Reach (s : A.S) (t : ℕ) (s' : A.S) : Prop :=
  ∃ ls, A.Run s ls ∧ ls.length = t ∧ A.after s ls = s'

/-- The halted accepting runs from `s`. -/
abbrev AccRun (acc : A.S → Prop) (s : A.S) : Type :=
  {ls : List A.Λ // A.Run s ls ∧ A.Halted (A.after s ls) ∧ acc (A.after s ls)}

/-- At most one label is enabled in every state. -/
def Det : Prop := ∀ s l₁ l₂, A.en s l₁ → A.en s l₂ → l₁ = l₂

/-- `n` forced steps lead from `s` to `s'`: in each of the `n` states exactly one label is enabled. -/
def DetReach : A.S → ℕ → A.S → Prop
  | s, 0, s' => s' = s
  | s, n + 1, s' => ∃ l₀, (∀ l, A.en s l ↔ l = l₀) ∧ DetReach (A.ap s l₀) n s'

variable {A}

theorem run_append : ∀ {s : A.S} {ls ms : List A.Λ},
    A.Run s (ls ++ ms) ↔ A.Run s ls ∧ A.Run (A.after s ls) ms
  | _, [], _ => by simp [Run, after]
  | s, l :: ls, ms => by
    show A.en s l ∧ A.Run (A.ap s l) (ls ++ ms) ↔
      (A.en s l ∧ A.Run (A.ap s l) ls) ∧ A.Run (A.after (A.ap s l) ls) ms
    rw [run_append, and_assoc]

theorem after_append : ∀ (s : A.S) (ls ms : List A.Λ),
    A.after s (ls ++ ms) = A.after (A.after s ls) ms
  | _, [], _ => rfl
  | s, l :: ls, ms => after_append (A.ap s l) ls ms

theorem reach_zero {s s' : A.S} : A.Reach s 0 s' ↔ s' = s := by
  constructor
  · rintro ⟨ls, -, hl, ha⟩
    have h0 : ls = [] := List.length_eq_zero_iff.1 hl
    subst h0
    exact ha.symm
  · rintro rfl
    exact ⟨[], trivial, rfl, rfl⟩

theorem Reach.refl (s : A.S) : A.Reach s 0 s := reach_zero.2 rfl

theorem reach_succ {s s' : A.S} {t : ℕ} :
    A.Reach s (t + 1) s' ↔ ∃ l, A.en s l ∧ A.Reach (A.ap s l) t s' := by
  constructor
  · rintro ⟨ls, hr, hl, ha⟩
    match ls, hr, hl, ha with
    | l :: ls, hr, hl, ha => exact ⟨l, hr.1, ls, hr.2, by simpa using hl, ha⟩
  · rintro ⟨l, hen, ls, hr, hl, ha⟩
    exact ⟨l :: ls, ⟨hen, hr⟩, by simp [hl], ha⟩

theorem Reach.step {s : A.S} {l : A.Λ} (h : A.en s l) : A.Reach s 1 (A.ap s l) :=
  reach_succ.2 ⟨l, h, Reach.refl _⟩

theorem Reach.trans {s s' s'' : A.S} {m n : ℕ} (h₁ : A.Reach s m s') (h₂ : A.Reach s' n s'') :
    A.Reach s (m + n) s'' := by
  obtain ⟨ls, hr, hl, rfl⟩ := h₁
  obtain ⟨ms, hr', hl', rfl⟩ := h₂
  exact ⟨ls ++ ms, run_append.2 ⟨hr, hr'⟩, by simp [hl, hl'], after_append _ _ _⟩

theorem Reach.split {s s'' : A.S} {m n : ℕ} (h : A.Reach s (m + n) s'') :
    ∃ s', A.Reach s m s' ∧ A.Reach s' n s'' := by
  obtain ⟨ls, hr, hl, rfl⟩ := h
  have hr' : A.Run s (ls.take m ++ ls.drop m) := by rw [List.take_append_drop]; exact hr
  obtain ⟨h1, h2⟩ := run_append.1 hr'
  refine ⟨A.after s (ls.take m), ⟨ls.take m, h1, ?_, rfl⟩, ⟨ls.drop m, h2, ?_, ?_⟩⟩
  · rw [List.length_take, hl]; omega
  · rw [List.length_drop, hl]; omega
  · rw [← after_append, List.take_append_drop]

/-- If no run has `T + 1` steps then no run has more. -/
theorem not_reach_mono {s : A.S} {T T' : ℕ} (h : ∀ c, ¬ A.Reach s (T + 1) c) (hle : T ≤ T') :
    ∀ c, ¬ A.Reach s (T' + 1) c := by
  intro c hc
  obtain ⟨k, rfl⟩ : ∃ k, T' = T + k := ⟨T' - T, by omega⟩
  have hc' : A.Reach s (T + 1 + k) c := by
    have : T + k + 1 = T + 1 + k := by omega
    rw [this] at hc
    exact hc
  obtain ⟨s', h1, -⟩ := hc'.split
  exact h s' h1

/-! ## Systems that differ only in the presentation of `en` -/

theorem run_congr {S Λ : Type} {en₁ en₂ : S → Λ → Prop} {ap : S → Λ → S}
    (h : ∀ s l, en₁ s l ↔ en₂ s l) :
    ∀ (ls : List Λ) (s : S), Run ⟨S, Λ, en₁, ap⟩ s ls ↔ Run ⟨S, Λ, en₂, ap⟩ s ls
  | [], _ => Iff.rfl
  | l :: ls, s => and_congr (h s l) (run_congr h ls (ap s l))

theorem after_congr {S Λ : Type} (en₁ en₂ : S → Λ → Prop) (ap : S → Λ → S) :
    ∀ (ls : List Λ) (s : S), after ⟨S, Λ, en₁, ap⟩ s ls = after ⟨S, Λ, en₂, ap⟩ s ls
  | [], _ => rfl
  | l :: ls, s => after_congr en₁ en₂ ap ls (ap s l)

theorem reach_congr {S Λ : Type} {en₁ en₂ : S → Λ → Prop} {ap : S → Λ → S}
    (h : ∀ s l, en₁ s l ↔ en₂ s l) {s s' : S} {t : ℕ} :
    Reach ⟨S, Λ, en₁, ap⟩ s t s' ↔ Reach ⟨S, Λ, en₂, ap⟩ s t s' := by
  constructor
  · rintro ⟨ls, hr, hl, ha⟩
    exact ⟨ls, (run_congr h ls s).1 hr, hl, (after_congr en₁ en₂ ap ls s).symm.trans ha⟩
  · rintro ⟨ls, hr, hl, ha⟩
    exact ⟨ls, (run_congr h ls s).2 hr, hl, (after_congr en₁ en₂ ap ls s).trans ha⟩

theorem halted_congr {S Λ : Type} {en₁ en₂ : S → Λ → Prop} {ap : S → Λ → S}
    (h : ∀ s l, en₁ s l ↔ en₂ s l) {s : S} :
    Halted ⟨S, Λ, en₁, ap⟩ s ↔ Halted ⟨S, Λ, en₂, ap⟩ s :=
  forall_congr' fun l => not_congr (h s l)

/-! ## Deterministic systems -/

theorem Det.run_unique (hd : A.Det) : ∀ (ls₁ ls₂ : List A.Λ) (s : A.S),
    A.Run s ls₁ → A.Halted (A.after s ls₁) → A.Run s ls₂ → A.Halted (A.after s ls₂) → ls₁ = ls₂
  | [], [], _, _, _, _, _ => rfl
  | [], l :: _, _, _, hh, hr, _ => absurd hr.1 (hh l)
  | l :: _, [], _, hr, _, _, hh => absurd hr.1 (hh l)
  | l₁ :: ls₁, l₂ :: ls₂, s, hr₁, hh₁, hr₂, hh₂ => by
    have hl : l₁ = l₂ := hd s l₁ l₂ hr₁.1 hr₂.1
    subst hl
    rw [Det.run_unique hd ls₁ ls₂ (A.ap s l₁) hr₁.2 hh₁ hr₂.2 hh₂]

/-- In a deterministic system the halted state reached from `s` is unique. -/
theorem Det.halt_unique (hd : A.Det) {s a a' : A.S} {t t' : ℕ} (h : A.Reach s t a) (hh : A.Halted a)
    (h' : A.Reach s t' a') (hh' : A.Halted a') : a = a' := by
  obtain ⟨ls, hr, -, rfl⟩ := h
  obtain ⟨ls', hr', -, rfl⟩ := h'
  rw [hd.run_unique ls ls' s hr hh hr' hh']

/-! ## Forced prefixes -/

theorem DetReach.reach : ∀ {n : ℕ} {s s' : A.S}, A.DetReach s n s' → A.Reach s n s'
  | 0, _, _, h => reach_zero.2 h
  | _ + 1, _, _, ⟨l₀, hl, h⟩ => reach_succ.2 ⟨l₀, (hl l₀).2 rfl, DetReach.reach h⟩

theorem DetReach.reach_cancel : ∀ {n : ℕ} {s s' x : A.S} {t : ℕ},
    A.DetReach s n s' → A.Reach s (n + t) x → A.Reach s' t x
  | 0, s, s', _, t, h, hr => by
    have h0 : s' = s := h
    rw [Nat.zero_add] at hr
    rw [h0]
    exact hr
  | n + 1, s, s', x, t, ⟨l₀, hl, h⟩, hr => by
    have he : n + 1 + t = (n + t) + 1 := by omega
    rw [he] at hr
    obtain ⟨l, hen, hr'⟩ := reach_succ.1 hr
    obtain rfl := (hl l).1 hen
    exact DetReach.reach_cancel h hr'

theorem detStep_accEquiv (acc : A.S → Prop) {s : A.S} {l₀ : A.Λ} (hl : ∀ l, A.en s l ↔ l = l₀) :
    Nonempty (A.AccRun acc s ≃ A.AccRun acc (A.ap s l₀)) := by
  let g : A.AccRun acc (A.ap s l₀) → A.AccRun acc s := fun r =>
    ⟨l₀ :: r.1, ⟨(hl l₀).2 rfl, r.2.1⟩, r.2.2.1, r.2.2.2⟩
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro r₁ r₂ he
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2
  · rintro ⟨ls, hr, hh, ha⟩
    cases ls with
    | nil => exact absurd ((hl l₀).2 rfl) (hh l₀)
    | cons l ms =>
      obtain rfl := (hl l).1 hr.1
      exact ⟨⟨ms, hr.2, hh, ha⟩, rfl⟩

theorem DetReach.accEquiv (acc : A.S → Prop) : ∀ {n : ℕ} {s s' : A.S}, A.DetReach s n s' →
    Nonempty (A.AccRun acc s ≃ A.AccRun acc s')
  | 0, s, s', h => by
    have h0 : s' = s := h
    rw [h0]
    exact ⟨Equiv.refl _⟩
  | _ + 1, _, _, ⟨_, hl, h⟩ => by
    obtain ⟨e₁⟩ := detStep_accEquiv acc hl
    obtain ⟨e₂⟩ := DetReach.accEquiv acc h
    exact ⟨e₁.trans e₂⟩

end Sys

/-- A step bisimulation with a translation of labels: for related states the enabled labels correspond one to
one and lead to related states. -/
structure Bisim (A B : Sys) where
  /-- The relation between the states. -/
  R : A.S → B.S → Prop
  /-- The translation of a label, for a related pair of states. -/
  φ : A.S → B.S → A.Λ → B.Λ
  fwd_en : ∀ {a b l}, R a b → A.en a l → B.en b (φ a b l)
  fwd_R : ∀ {a b l}, R a b → A.en a l → R (A.ap a l) (B.ap b (φ a b l))
  bwd : ∀ {a b l'}, R a b → B.en b l' → ∃ l, A.en a l ∧ φ a b l = l'
  inj : ∀ {a b l₁ l₂}, R a b → A.en a l₁ → A.en a l₂ → φ a b l₁ = φ a b l₂ → l₁ = l₂

namespace Bisim

variable {A B : Sys} (h : Bisim A B)

/-- The translation of a run. -/
def map : A.S → B.S → List A.Λ → List B.Λ
  | _, _, [] => []
  | a, b, l :: ls => h.φ a b l :: map (A.ap a l) (B.ap b (h.φ a b l)) ls

theorem map_length : ∀ (a : A.S) (b : B.S) (ls : List A.Λ), (h.map a b ls).length = ls.length
  | _, _, [] => rfl
  | a, b, l :: ls => by simp [map, map_length]

theorem run_map : ∀ {a : A.S} {b : B.S} (ls : List A.Λ), h.R a b → A.Run a ls →
    B.Run b (h.map a b ls) ∧ h.R (A.after a ls) (B.after b (h.map a b ls))
  | _, _, [], hR, _ => ⟨trivial, hR⟩
  | _, _, _ :: ls, hR, hr => by
    obtain ⟨h1, h2⟩ := run_map ls (h.fwd_R hR hr.1) hr.2
    exact ⟨⟨h.fwd_en hR hr.1, h1⟩, h2⟩

theorem map_inj : ∀ {a : A.S} {b : B.S} (ls₁ ls₂ : List A.Λ), h.R a b → A.Run a ls₁ → A.Run a ls₂ →
    h.map a b ls₁ = h.map a b ls₂ → ls₁ = ls₂
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, [], _ :: _, _, _, _, he => by simp [map] at he
  | _, _, _ :: _, [], _, _, _, he => by simp [map] at he
  | a, b, l₁ :: ls₁, l₂ :: ls₂, hR, h₁, h₂, he => by
    simp only [map, List.cons.injEq] at he
    have hl : l₁ = l₂ := h.inj hR h₁.1 h₂.1 he.1
    subst hl
    rw [map_inj ls₁ ls₂ (h.fwd_R hR h₁.1) h₁.2 h₂.2 he.2]

theorem map_surj : ∀ {a : A.S} {b : B.S} (ms : List B.Λ), h.R a b → B.Run b ms →
    ∃ ls, A.Run a ls ∧ h.map a b ls = ms
  | _, _, [], _, _ => ⟨[], trivial, rfl⟩
  | _, _, _ :: ms, hR, hr => by
    obtain ⟨l, hl, rfl⟩ := h.bwd hR hr.1
    obtain ⟨ls, hls, rfl⟩ := map_surj ms (h.fwd_R hR hl) hr.2
    exact ⟨l :: ls, ⟨hl, hls⟩, rfl⟩

theorem halted_iff {a : A.S} {b : B.S} (hR : h.R a b) : A.Halted a ↔ B.Halted b := by
  constructor
  · intro ha l' hl'
    obtain ⟨l, hl, -⟩ := h.bwd hR hl'
    exact ha l hl
  · intro hb l hl
    exact hb _ (h.fwd_en hR hl)

/-- Related states have equivalent sets of halted accepting runs. -/
theorem accEquiv {accA : A.S → Prop} {accB : B.S → Prop}
    (hacc : ∀ a b, h.R a b → (accA a ↔ accB b)) {a : A.S} {b : B.S} (hR : h.R a b) :
    Nonempty (A.AccRun accA a ≃ B.AccRun accB b) := by
  let f : A.AccRun accA a → B.AccRun accB b := fun r =>
    ⟨h.map a b r.1, (h.run_map r.1 hR r.2.1).1,
      (h.halted_iff (h.run_map r.1 hR r.2.1).2).1 r.2.2.1,
      (hacc _ _ (h.run_map r.1 hR r.2.1).2).1 r.2.2.2⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro r₁ r₂ he
    exact Subtype.ext (h.map_inj r₁.1 r₂.1 hR r₁.2.1 r₂.2.1 (congrArg Subtype.val he))
  · rintro ⟨ms, hm, hh, ha⟩
    obtain ⟨ls, hls, rfl⟩ := h.map_surj ms hR hm
    have hR' := (h.run_map ls hR hls).2
    exact ⟨⟨ls, hls, (h.halted_iff hR').2 hh, (hacc _ _ hR').2 ha⟩, rfl⟩

theorem reach_fwd {a a' : A.S} {b : B.S} {t : ℕ} (hR : h.R a b) (hr : A.Reach a t a') :
    ∃ b', B.Reach b t b' ∧ h.R a' b' := by
  obtain ⟨ls, hls, hl, rfl⟩ := hr
  exact ⟨_, ⟨h.map a b ls, (h.run_map ls hR hls).1, by rw [h.map_length, hl], rfl⟩,
    (h.run_map ls hR hls).2⟩

theorem reach_bwd {a : A.S} {b b' : B.S} {t : ℕ} (hR : h.R a b) (hr : B.Reach b t b') :
    ∃ a', A.Reach a t a' ∧ h.R a' b' := by
  obtain ⟨ms, hms, hl, rfl⟩ := hr
  obtain ⟨ls, hls, rfl⟩ := h.map_surj ms hR hms
  exact ⟨_, ⟨ls, hls, by rw [← hl, h.map_length], rfl⟩, (h.run_map ls hR hls).2⟩

end Bisim

end StandardMTBridge
