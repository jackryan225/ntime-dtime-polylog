import StandardMTBridge.PairToPrefix
import StandardMTBridge.PrefixToPair
import StandardMTBridge.Guard

/-!
# Verifiers: the pair layout `(x, w)` and the prefix layout `withGuess w x`, and the limited-guess classes

* `pairVerifier_to_prefix`: a textbook verifier with `x` on tape `0` and the guess `w` on tape `1` → a
  `C1Challenge` machine on the single input `withGuess w x`.
* `prefixVerifier_to_pair`: the converse.

Both translate ALL pairs `(x, w)`, whatever the length of `w`, within `a (t + |x| + |w| + 1)` steps.

* `limited_iff`, `coLimited_iff`: `NTIME[n; ⌊2 log n⌋]` and `coNTIME[n; ⌊2 log n⌋]` are the same classes in both
  models. The guess budgets agree for `|x| ≥ 2` (`paperGuessLen_eq`); on the inputs of length `0` and `1`, where the
  manuscript's budget is `2` and the release's is `0`, the three answers are hardwired (`Paper.guardV`). The clocks
  `c max(|x|, 1)` and `c (|withGuess w x| + 1)` are within a constant factor because `|w| ≤ |x|` (`guessLen_le`).
-/

namespace StandardMTBridge

open C1Challenge Turing

attribute [local instance] blankInhabited

/-! ## The two layouts -/

/-- **Pair → prefix.** -/
theorem pairVerifier_to_prefix (P : Paper.Verifier) :
    ∃ (V : Machine) (a : ℕ), 0 < a ∧
      ∀ x w b t, Paper.PairHaltsWithin P x w b t →
        HaltsWithin V (withGuess w x) b (a * (t + x.length + w.length + 1)) := by
  let M := P.toNTM
  let g : Fin (M.k + 1) := ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one P.two_tapes)⟩
  have hg1 : (g : ℕ) = 1 := rfl
  have hg : g ≠ 0 := fun h => absurd (congrArg Fin.val h) (by rw [hg1]; exact Nat.one_ne_zero)
  have hlen := p2l_code_length M B3 B3.s0 (boot3 M g) (toNTM_length P.toDTM)
  refine ⟨detOf (p2lV M g), 3, by norm_num, fun x w b t h => ?_⟩
  obtain ⟨t', ht', c, hc, hh, hb⟩ := (Paper.pairHaltsWithin_iff P x w b t).1 h
  obtain ⟨d₀, hd₀, hR⟩ := boot3_run (M := M) (g := g) hg x w
  have hinp : (fun i : Fin (M.k + 1) => if i = 0 then x else if i = g then w else []) =
      fun i : Fin (M.k + 1) => if i = 0 then x else if (i : ℕ) = 1 then w else [] := by
    funext i
    by_cases h1 : i = g
    · rw [h1]
      simp [hg, hg1]
    · have : ¬ ((i : ℕ) = 1) := fun h => h1 (Fin.ext h)
      simp [h1, this]
  rw [hinp] at hR
  obtain ⟨d, hd, hRd⟩ := (p2lBisim M B3 B3.s0 (boot3 M g)).reach_fwd hR hc
  have hhalt := ((p2lBisim M B3 B3.s0 (boot3 M g)).halted_iff hRd).1 hh
  have hacc : (p2lV M g).accept d.q = b := by
    rw [p2l_acc M B3 B3.s0 (boot3 M g) hRd]
    exact hb
  exact haltsWithin_mono (haltsWithin_detOf hlen (hd₀.trans hd) hhalt hacc) (by omega)

/-- **Prefix → pair.** -/
theorem prefixVerifier_to_pair (V : Machine) :
    ∃ (P : Paper.Verifier) (a : ℕ), 0 < a ∧
      ∀ x w b t, HaltsWithin V (withGuess w x) b t →
        Paper.PairHaltsWithin P x w b (a * (t + x.length + w.length + 1)) := by
  obtain ⟨m, e, he0⟩ := exists_tapeEquiv V.K V.inputTape
  let W := NTimeGuards.toN V
  let g : Fin (m + 1 + 1) := 1
  let ι : W.K → Fin (m + 1 + 1) := fun κ => Fin.succAbove 1 (e κ)
  have hg1 : (g : ℕ) = 1 := rfl
  have hg : g ≠ 0 := fun h => absurd (congrArg Fin.val h) (by rw [hg1]; exact Nat.one_ne_zero)
  have hι : Function.Injective ι := fun a b h => e.injective (Fin.succAbove_right_injective h)
  have hι0 : ι W.inputTape = 0 := by
    show Fin.succAbove 1 (e V.inputTape) = 0
    rw [he0]
    exact Fin.succAbove_ne_zero_zero hg
  have hιg : ∀ κ, ι κ ≠ g := fun κ => Fin.succAbove_ne 1 (e κ)
  have hlen := l2p_code_length W (m + 1) ι B4 B4.go (boot4 W (m + 1) g) (toN_length V)
  refine ⟨{ toDTM := (l2pV W (m + 1) ι g).detOf, two_tapes := Nat.le_add_left 1 m }, 4, by norm_num,
    fun x w b t h => ?_⟩
  obtain ⟨t', ht', d, hd, hh, hb⟩ := (haltsWithin_iff V (withGuess w x) b t).1 h
  obtain ⟨c₀, hc₀, hR⟩ := boot4_run (V := W) (k := m + 1) (ι := ι) (g := g) hg hι hι0 hιg x w
  have hinp : (fun i : Fin (m + 1 + 1) => if i = 0 then x else if i = g then w else []) =
      fun i : Fin (m + 1 + 1) => if i = 0 then x else if (i : ℕ) = 1 then w else [] := by
    funext i
    by_cases h1 : i = g
    · rw [h1]
      simp [hg, hg1]
    · have : ¬ ((i : ℕ) = 1) := fun h => h1 (Fin.ext h)
      simp [h1, this]
  rw [hinp] at hc₀
  obtain ⟨c, hc, hRc⟩ := (l2pBisim W (m + 1) ι B4 B4.go (boot4 W (m + 1) g) hι).reach_fwd hR hd
  have hhalt := ((l2pBisim W (m + 1) ι B4 B4.go (boot4 W (m + 1) g) hι).halted_iff hRc).1 hh
  have hacc : (l2pV W (m + 1) ι g).accept c.q = b := by
    rw [l2p_acc W (m + 1) ι B4 B4.go (boot4 W (m + 1) g) hRc]
    exact hb
  refine (Paper.pairHaltsWithin_iff _ x w b _).2 ⟨3 * w.length + 4 + t', by omega, c, ?_, ?_, hacc⟩
  · exact (Paper.reach_detOf hlen).2 (hc₀.trans hc)
  · exact (Paper.halted_detOf hlen).2 hhalt

/-! ## Guess budgets -/

theorem paperGuessLen_eq {n : ℕ} (h : 2 ≤ n) : Paper.guessLen n = guessLen n := by
  unfold Paper.guessLen guessLen
  rw [Nat.max_eq_left h]

theorem sq_lt_two_pow (n : ℕ) : n ^ 2 < 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have e1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have e2 : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    have e3 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- The guess is not longer than the input. -/
theorem guessLen_le (n : ℕ) : guessLen n ≤ n := by
  unfold guessLen
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by positivity) (sq_lt_two_pow n))

/-! ## The class transfer, for one input -/

/-- From one presentation of a limited-guess verifier to another, on one input: either the guess lengths agree and
answers are carried over, or the second verifier gives the answer `lx` on every guess. Covers "some guess" and
"every guess". -/
theorem transfer_one (ℓ₁ ℓ₂ : ℕ) (H₁ H₂ : List Bool → Bool → Prop) (lx : Bool)
    (u₂ : ∀ w b b', H₂ w b → H₂ w b' → b = b')
    (hcase : (ℓ₁ = ℓ₂ ∧ ∀ w b, w.length = ℓ₂ → H₁ w b → H₂ w b) ∨ (∀ w, w.length = ℓ₂ → H₂ w lx))
    (tot₁ : ∀ w, w.length = ℓ₁ → ∃ b, H₁ w b) :
    (∀ w, w.length = ℓ₂ → ∃ b, H₂ w b) ∧
    ((lx = true ↔ ∃ w, w.length = ℓ₁ ∧ H₁ w true) → (lx = true ↔ ∃ w, w.length = ℓ₂ ∧ H₂ w true)) ∧
    ((lx = true ↔ ∀ w, w.length = ℓ₁ → H₁ w true) → (lx = true ↔ ∀ w, w.length = ℓ₂ → H₂ w true)) := by
  rcases hcase with ⟨rfl, hf⟩ | hs
  · refine ⟨fun w hw => ?_, fun hE => ?_, fun hA => ?_⟩
    · obtain ⟨b, hb⟩ := tot₁ w hw
      exact ⟨b, hf w b hw hb⟩
    · refine hE.trans ⟨?_, ?_⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w, hw, hf w true hw h⟩
      · rintro ⟨w, hw, h⟩
        obtain ⟨b, hb⟩ := tot₁ w hw
        obtain rfl := u₂ w b true (hf w b hw hb) h
        exact ⟨w, hw, hb⟩
    · refine hA.trans ⟨?_, ?_⟩
      · intro h w hw
        exact hf w true hw (h w hw)
      · intro h w hw
        obtain ⟨b, hb⟩ := tot₁ w hw
        obtain rfl := u₂ w b true (hf w b hw hb) (h w hw)
        exact hb
  · have hw₀ : (List.replicate ℓ₂ false).length = ℓ₂ := List.length_replicate ..
    refine ⟨fun w hw => ⟨lx, hs w hw⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · intro h
      have := hs _ hw₀
      rw [h] at this
      exact ⟨_, hw₀, this⟩
    · rintro ⟨w, hw, h⟩
      exact u₂ w lx true (hs w hw) h
    · intro h w hw
      have := hs w hw
      rwa [h] at this
    · intro h
      exact u₂ _ lx true (hs _ hw₀) (h _ hw₀)

/-! ## The classes -/

/-- From a textbook verifier with the clock `c max(|x|, 1)` to a `C1Challenge` verifier with the clock
`c' (|withGuess w x| + 1)`; the answers on the inputs of length `0` and `1` are those of `L`. -/
theorem paper_to_lean_core (L : List Bool → Bool) (P : Paper.Verifier) (c : ℕ) :
    ∃ (V : Machine) (c' : ℕ), ∀ x : List Bool,
      (2 ≤ x.length → ∀ w b, Paper.PairHaltsWithin P x w b (c * max x.length 1) →
        HaltsWithin V (withGuess w x) b (c' * ((withGuess w x).length + 1))) ∧
      (x.length ≤ 1 → ∀ w, HaltsWithin V (withGuess w x) (L x) (c' * ((withGuess w x).length + 1))) := by
  obtain ⟨V, a, -, hV⟩ := pairVerifier_to_prefix (Paper.guardV P L)
  have e : ∀ n g : ℕ, a * (c + 5) * (2 * g + 1 + n + 1) =
      a * (c * n + 2 * (c * g) + 2 * c + 5 * (2 * g + 1 + n + 1)) := fun n g => by ring
  refine ⟨V, a * (c + 5), fun x => ⟨fun hx w b h => ?_, fun hx w => ?_⟩⟩
  · refine haltsWithin_mono (hV x w b _ (Paper.guardV_long P L hx h)) ?_
    rw [withGuess_length, Nat.max_eq_left (by omega : 1 ≤ x.length), e]
    exact Nat.mul_le_mul_left a (by omega)
  · refine haltsWithin_mono (hV x w (L x) _ (Paper.guardV_short P L w hx)) ?_
    rw [withGuess_length, e]
    exact Nat.mul_le_mul_left a (by omega)

/-- From a `C1Challenge` verifier with the clock `c (|withGuess w x| + 1)` to a textbook verifier with the clock
`c' max(|x|, 1)`; the answers on the inputs of length `0` and `1` are those of `L`. -/
theorem lean_to_paper_core (L : List Bool → Bool) (V : Machine) (c : ℕ) :
    ∃ (P : Paper.Verifier) (c' : ℕ), ∀ x : List Bool,
      (2 ≤ x.length → ∀ w b, w.length = guessLen x.length →
        HaltsWithin V (withGuess w x) b (c * ((withGuess w x).length + 1)) →
        Paper.PairHaltsWithin P x w b (c' * max x.length 1)) ∧
      (x.length ≤ 1 → ∀ w, Paper.PairHaltsWithin P x w (L x) (c' * max x.length 1)) := by
  obtain ⟨P, a, -, hP⟩ := prefixVerifier_to_pair V
  refine ⟨Paper.guardV P L, a * (4 * c + 3) + 3, fun x => ⟨fun hx w b hw h => ?_, fun hx w => ?_⟩⟩
  · refine Paper.pairHaltsWithin_mono (Paper.guardV_long P L hx (hP x w b _ h)) ?_
    have hg : w.length ≤ x.length := by rw [hw]; exact guessLen_le x.length
    rw [withGuess_length, Nat.max_eq_left (by omega : 1 ≤ x.length)]
    have h1 : c * (2 * w.length + 1 + x.length + 1) ≤ c * (4 * x.length) := Nat.mul_le_mul_left c (by omega)
    have h2 : c * (2 * w.length + 1 + x.length + 1) + x.length + w.length + 1 ≤ (4 * c + 3) * x.length := by
      have e : (4 * c + 3) * x.length = c * (4 * x.length) + 3 * x.length := by ring
      rw [e]
      omega
    calc a * (c * (2 * w.length + 1 + x.length + 1) + x.length + w.length + 1) + 4
        ≤ a * ((4 * c + 3) * x.length) + 3 * x.length :=
          Nat.add_le_add (Nat.mul_le_mul_left a h2) (by omega)
      _ = (a * (4 * c + 3) + 3) * x.length := by ring
  · refine Paper.pairHaltsWithin_mono (Paper.guardV_short P L w hx) ?_
    have h1 : 1 ≤ max x.length 1 := le_max_right _ _
    calc 3 = 3 * 1 := rfl
      _ ≤ (a * (4 * c + 3) + 3) * max x.length 1 := Nat.mul_le_mul (Nat.le_add_left _ _) h1

/-- `NTIME[n; ⌊2 log n⌋]` is the same class in both models. -/
theorem limited_iff (L : List Bool → Bool) : Paper.NTIMELinLog L ↔ NTIMELinLog L := by
  constructor
  · rintro ⟨P, c, hP⟩
    obtain ⟨V, c', hV⟩ := paper_to_lean_core L P c
    refine ⟨V, c', fun x => ?_⟩
    have t := transfer_one (Paper.guessLen x.length) (guessLen x.length)
      (fun w b => Paper.PairHaltsWithin P x w b (c * max x.length 1))
      (fun w b => HaltsWithin V (withGuess w x) b (c' * ((withGuess w x).length + 1))) (L x)
      (fun w b b' h h' => halts_unique V h h')
      (by
        by_cases hx : 2 ≤ x.length
        · exact Or.inl ⟨paperGuessLen_eq hx, fun w b _ h => (hV x).1 hx w b h⟩
        · exact Or.inr fun w _ => (hV x).2 (by omega) w)
      (hP x).1
    exact ⟨t.1, t.2.1 (hP x).2⟩
  · rintro ⟨V, c, hV⟩
    obtain ⟨P, c', hP⟩ := lean_to_paper_core L V c
    refine ⟨P, c', fun x => ?_⟩
    have t := transfer_one (guessLen x.length) (Paper.guessLen x.length)
      (fun w b => HaltsWithin V (withGuess w x) b (c * ((withGuess w x).length + 1)))
      (fun w b => Paper.PairHaltsWithin P x w b (c' * max x.length 1)) (L x)
      (fun w b b' h h' => Paper.pairHalts_unique h h')
      (by
        by_cases hx : 2 ≤ x.length
        · exact Or.inl ⟨(paperGuessLen_eq hx).symm,
            fun w b hw h => (hP x).1 hx w b (hw.trans (paperGuessLen_eq hx)) h⟩
        · exact Or.inr fun w _ => (hP x).2 (by omega) w)
      (hV x).1
    exact ⟨t.1, t.2.1 (hV x).2⟩

/-- `coNTIME[n; ⌊2 log n⌋]` is the same class in both models. -/
theorem coLimited_iff (L : List Bool → Bool) : Paper.coNTIMELinLog L ↔ coNTIMELinLog L := by
  constructor
  · rintro ⟨P, c, hP⟩
    obtain ⟨V, c', hV⟩ := paper_to_lean_core L P c
    refine ⟨V, c', fun x => ?_⟩
    have t := transfer_one (Paper.guessLen x.length) (guessLen x.length)
      (fun w b => Paper.PairHaltsWithin P x w b (c * max x.length 1))
      (fun w b => HaltsWithin V (withGuess w x) b (c' * ((withGuess w x).length + 1))) (L x)
      (fun w b b' h h' => halts_unique V h h')
      (by
        by_cases hx : 2 ≤ x.length
        · exact Or.inl ⟨paperGuessLen_eq hx, fun w b _ h => (hV x).1 hx w b h⟩
        · exact Or.inr fun w _ => (hV x).2 (by omega) w)
      (hP x).1
    exact ⟨t.1, t.2.2 (hP x).2⟩
  · rintro ⟨V, c, hV⟩
    obtain ⟨P, c', hP⟩ := lean_to_paper_core L V c
    refine ⟨P, c', fun x => ?_⟩
    have t := transfer_one (guessLen x.length) (Paper.guessLen x.length)
      (fun w b => HaltsWithin V (withGuess w x) b (c * ((withGuess w x).length + 1)))
      (fun w b => Paper.PairHaltsWithin P x w b (c' * max x.length 1)) (L x)
      (fun w b b' h h' => Paper.pairHalts_unique h h')
      (by
        by_cases hx : 2 ≤ x.length
        · exact Or.inl ⟨(paperGuessLen_eq hx).symm,
            fun w b hw h => (hP x).1 hx w b (hw.trans (paperGuessLen_eq hx)) h⟩
        · exact Or.inr fun w _ => (hP x).2 (by omega) w)
      (hV x).1
    exact ⟨t.1, t.2.2 (hV x).2⟩

end StandardMTBridge
