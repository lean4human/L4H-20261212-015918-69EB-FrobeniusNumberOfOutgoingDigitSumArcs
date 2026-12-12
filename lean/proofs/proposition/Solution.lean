import Target

/-
The digit-closure and cofiniteness lemmas are adapted from The Omega Institute's
TruReTuring library under Apache-2.0. They use the local digit-sum definition and
are combined with the periodic residue and finite bound arguments from
https://github.com/lean4human/L4H-20261212-020328-6A04-DigitSumArcClassificationInTheProperSubsetCase/pull/2
under CC BY 4.0. The new list recurrence also establishes computability.
https://github.com/the-omega-institute/trureturing/blob/5019e7e5695ef13d81ffb7db68657ad7f7da11a9/D5/S3/Arith/Density/PhunphayapNoppakaewPongsriiamDigitSumArcs.lean
The Apache 2.0 license is reproduced in docs/licenses/trureturing-Apache-2.0.txt.
-/

private theorem DigitFrobenius.cycle (b n : ℕ) (hn : 0 < n) :
    ∃ j k : ℕ, j < k ∧ k ≤ n ∧ b ^ j ≡ b ^ k [MOD n] := by
  let residue : Fin (n + 1) → Fin n := fun i =>
    ⟨b ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  have hval := congrArg Fin.val heq
  change b ^ i.val ≡ b ^ j.val [MOD n] at hval
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i.val, j.val, h, by omega, hval⟩
  · exact ⟨j.val, i.val, h, by omega, hval.symm⟩

private theorem DigitFrobenius.advance {b n j k : ℕ} (hjk : j ≤ k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) {e : ℕ} (he : j ≤ e) :
    b ^ e ≡ b ^ (e + (k - j)) [MOD n] := by
  have he₁ : j + (e - j) = e := by omega
  have he₂ : k + (e - j) = e + (k - j) := by omega
  simpa only [← pow_add, he₁, he₂] using hmod.mul_right (b ^ (e - j))

private theorem DigitFrobenius.delay {b n j k e : ℕ} (hjk : j < k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) (he : j ≤ e) (t : ℕ) :
    b ^ e ≡ b ^ (e + t * (k - j)) [MOD n] := by
  induction t with
  | zero => simpa using Nat.ModEq.refl (b ^ e)
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (DigitFrobenius.advance hjk.le hmod (by omega))

private theorem DigitFrobenius.sum_concat {b : ℕ} (hb : 1 < b) (r U V : ℕ)
    (hU : 0 < U) (hV : V < b ^ r) :
    (Nat.digits b (b ^ r * U + V)).sum = (Nat.digits b U).sum + (Nat.digits b V).sum := by
  have hlen := (Nat.digits_length_le_iff hb V).mpr hV
  have h := congrArg List.sum (Nat.digits_append_zeroes_append_digits
    (b := b) (n := V) (m := U) (k := r - (Nat.digits b V).length) hb hU)
  rw [Nat.add_sub_of_le hlen] at h
  simpa [List.sum_append, List.sum_replicate, add_comm] using h.symm

private theorem DigitFrobenius.expand (b : ℕ) (digits : List ℕ) :
    ∃ exps : List ℕ, exps.length = digits.sum ∧
      (exps.map (b ^ ·)).sum = Nat.ofDigits b digits := by
  induction digits with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a digits ih =>
    obtain ⟨exp, hlen, hsum⟩ := ih
    refine ⟨List.replicate a 0 ++ exp.map Nat.succ, by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, mul_one, List.map_map, Nat.ofDigits_cons]
    have hscaled (l : List ℕ) :
        (l.map (fun x => b ^ x.succ)).sum = b * (l.map (b ^ ·)).sum := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
        rw [pow_succ']
    change a + (exp.map (fun x => b ^ x.succ)).sum = _
    rw [hscaled, hsum]

private theorem DigitFrobenius.sum_mod {n : ℕ} {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x, f x ≡ g x [MOD n]) : (l.map f).sum ≡ (l.map g).sum [MOD n] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using (h a).add ih

private theorem DigitFrobenius.realize {b n j k : ℕ} (hb : 1 < b) (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (exps : List ℕ) :
    ∃ W : ℕ, (Nat.digits b W).sum = exps.length ∧
      W ≡ b ^ n * (exps.map (b ^ ·)).sum [MOD n] := by
  induction exps with
  | nil => exact ⟨0, by simp, by simpa using Nat.ModEq.refl (n := n) 0⟩
  | cons e exps ih =>
    obtain ⟨W, hWdigits, hW⟩ := ih
    let len := (Nat.digits b W).length
    let p := k - j
    let shift := n + e + len * p
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hlarge : len ≤ shift := by
      have hmul := Nat.mul_le_mul_left len hp
      simp only [Nat.mul_one] at hmul
      dsimp only [shift]
      omega
    have hfit := (Nat.digits_length_le_iff hb W).mp hlarge
    have hperiod := DigitFrobenius.delay hjk hmod (e := n + e) (by omega) len
    have hterm : b ^ shift ≡ b ^ n * b ^ e [MOD n] := by
      simpa only [shift, p, pow_add b n e] using hperiod.symm
    refine ⟨b ^ shift + W, ?_, ?_⟩
    · have hconcat := DigitFrobenius.sum_concat hb shift 1 W (by decide) hfit
      simpa [Nat.digits_of_lt b 1 (by decide) hb,
        hWdigits, Nat.add_comm] using hconcat
    · simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using hterm.add hW


private abbrev DigitFrobenius.digitSum (b x : ℕ) : ℕ := (Nat.digits b x).sum

private def DigitFrobenius.Out (b n : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ (Nat.digits b N).sum = u}

private theorem DigitFrobenius.concat {b : ℕ} (hb : 2 ≤ b) (r U V : ℕ)
    (hV : V < b ^ r) :
    DigitFrobenius.digitSum b (b ^ r * U + V) =
      DigitFrobenius.digitSum b U + DigitFrobenius.digitSum b V := by
  by_cases hU : U = 0
  · simp [hU, DigitFrobenius.digitSum]
  · exact DigitFrobenius.sum_concat (by omega) r U V (by omega) hV

private theorem DigitFrobenius.sum_step {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    DigitFrobenius.digitSum b x = x % b + DigitFrobenius.digitSum b (x / b) := by
  by_cases hx : x = 0
  · simp [hx, DigitFrobenius.digitSum]
  · simpa [DigitFrobenius.digitSum] using congrArg List.sum (Nat.digits_def' (by omega : 1 < b)
      (Nat.pos_of_ne_zero hx))

private theorem DigitFrobenius.sum_cons {b : ℕ} (hb : 2 ≤ b) (q r : ℕ) (hr : r < b) :
    DigitFrobenius.digitSum b (b * q + r) = r + DigitFrobenius.digitSum b q := by
  rw [DigitFrobenius.sum_step hb]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega : 0 < b),
    Nat.div_eq_of_lt hr]

private theorem DigitFrobenius.sum_pos {b x : ℕ} (hx : 0 < x) : 0 < DigitFrobenius.digitSum b x := by
  have hne : Nat.digits b x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero b (by omega : x ≠ 0)
  have hmem := List.getLast_mem hne
  have hle := List.single_le_sum (fun y _ => Nat.zero_le y) _ hmem
  change 0 < (Nat.digits b x).sum
  omega

private theorem DigitFrobenius.sum_congr {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    x ≡ DigitFrobenius.digitSum b x [MOD b - 1] := by
  have h := Nat.ofDigits_modEq' b 1 (b - 1)
    (Nat.modEq_sub (by omega : 1 ≤ b)) (Nat.digits b x)
  simpa [Nat.ofDigits_digits, Nat.ofDigits_one, DigitFrobenius.digitSum] using h

private theorem DigitFrobenius.sum_complement {b : ℕ} (hb : 2 ≤ b) (L m : ℕ) (hm : m < b ^ L) :
    DigitFrobenius.digitSum b (b ^ L - 1 - m) + DigitFrobenius.digitSum b m = (b - 1) * L := by
  induction L generalizing m with
  | zero =>
      have : m = 0 := Nat.lt_one_iff.mp hm
      simp [this, DigitFrobenius.digitSum]
  | succ L ih =>
      have hp : 0 < b ^ L := pow_pos (by omega) _
      have hq : m / b < b ^ L := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
        simpa [pow_succ] using hm
      have hr := Nat.mod_lt m (by omega : 0 < b)
      have hdiv := Nat.mod_add_div m b
      have he : b ^ (L + 1) - 1 - m =
          b * (b ^ L - 1 - m / b) + (b - 1 - m % b) := by
        rw [pow_succ]
        have hsub := Nat.sub_add_cancel (show m / b ≤ b ^ L - 1 by omega)
        have hsub2 := Nat.sub_add_cancel (show m % b ≤ b - 1 by omega)
        have hsub3 := Nat.sub_add_cancel (show 1 ≤ b ^ L by omega)
        have hsub4 := Nat.sub_add_cancel (show 1 ≤ b by omega)
        have hmul := congrArg (fun t : ℕ => b * t)
          (show b ^ L - 1 - m / b + m / b + 1 = b ^ L by omega)
        simp only [mul_add, mul_one] at hmul
        have ht : b * (b ^ L - 1 - m / b) + (b - 1 - m % b) + m + 1 = b ^ L * b := by
          nlinarith
        omega
      rw [he, DigitFrobenius.sum_cons hb _ _ (by omega), DigitFrobenius.sum_step hb m]
      have hi := ih (m / b) hq
      rw [Nat.mul_succ]
      omega

private theorem DigitFrobenius.sum_multiple_complement {b n L : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hL : n < b ^ L) : DigitFrobenius.digitSum b (n * (b ^ L - 1)) = (b - 1) * L := by
  have hp : 0 < b ^ L := pow_pos (by omega) _
  have he : n * (b ^ L - 1) = b ^ L * (n - 1) + (b ^ L - 1 - (n - 1)) := by
    have hsub := Nat.sub_add_cancel (show 1 ≤ b ^ L by omega)
    have hsubn := Nat.sub_add_cancel hn
    have hs := Nat.sub_add_cancel (show n - 1 ≤ b ^ L - 1 by omega)
    nlinarith
  rw [he, DigitFrobenius.concat hb _ _ _ (by omega)]
  have h := DigitFrobenius.sum_complement hb L (n - 1) (by omega)
  omega



private theorem DigitFrobenius.out_add {b n u v : ℕ} (hb : 2 ≤ b) (hu : u ∈ DigitFrobenius.Out b n) (hv : v ∈ DigitFrobenius.Out b n) :
    u + v ∈ DigitFrobenius.Out b n := by
  obtain ⟨hu0, U, hU0, hUn, rfl⟩ := hu
  obtain ⟨hv0, V, hV0, hVn, rfl⟩ := hv
  let r := (Nat.digits b V).length
  refine ⟨by omega, V + b ^ r * U, by positivity,
    dvd_add hVn (dvd_mul_of_dvd_right hUn _), ?_⟩
  change DigitFrobenius.digitSum b (V + b ^ r * U) = DigitFrobenius.digitSum b U + DigitFrobenius.digitSum b V
  rw [Nat.add_comm V]
  exact DigitFrobenius.concat hb r U V
    ((Nat.digits_length_le_iff (by omega : 1 < b) V).mp (le_refl _))

private theorem DigitFrobenius.out_self {b n : ℕ} (hn : 1 ≤ n) : DigitFrobenius.digitSum b n ∈ DigitFrobenius.Out b n :=
  ⟨DigitFrobenius.sum_pos (by omega), n, by omega, dvd_refl _, rfl⟩

private theorem DigitFrobenius.out_dvd {b n u : ℕ} (hb : 2 ≤ b) (hu : u ∈ DigitFrobenius.Out b n) :
    Nat.gcd (b - 1) n ∣ u := by
  obtain ⟨_, N, _, hnN, rfl⟩ := hu
  exact ((DigitFrobenius.sum_congr hb N).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans hnN)

private theorem DigitFrobenius.out_complement {b n L : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hL : n < b ^ L) : (b - 1) * L ∈ DigitFrobenius.Out b n := by
  have hpos : 0 < n * (b ^ L - 1) := by
    apply Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, n * (b ^ L - 1), hpos, dvd_mul_right _ _, DigitFrobenius.sum_multiple_complement hb hn hL⟩
  rw [← DigitFrobenius.sum_multiple_complement hb hn hL]
  exact DigitFrobenius.sum_pos hpos

private theorem DigitFrobenius.out_setGcd {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    Nat.setGcd (DigitFrobenius.Out b n) = Nat.gcd (b - 1) n := by
  apply Nat.dvd_antisymm
  · let L := (Nat.digits b n).length
    have hL : n < b ^ L :=
      (Nat.digits_length_le_iff (by omega : 1 < b) n).mp (le_refl _)
    have hLp : n < b ^ (L + 1) := lt_of_lt_of_le hL
      (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : L ≤ L + 1))
    have h0 := Nat.setGcd_dvd_of_mem (DigitFrobenius.out_complement hb hn hL)
    have h1 := Nat.setGcd_dvd_of_mem (DigitFrobenius.out_complement hb hn hLp)
    have hc : Nat.setGcd (DigitFrobenius.Out b n) ∣ b - 1 :=
      (Nat.dvd_add_iff_right h0).mpr h1
    have hs := Nat.setGcd_dvd_of_mem (DigitFrobenius.out_self (b := b) hn)
    have hg := (DigitFrobenius.sum_congr hb n).gcd_eq
    apply (Nat.dvd_gcd hc hs).trans
    have he : Nat.gcd (b - 1) (DigitFrobenius.digitSum b n) = Nat.gcd (b - 1) n := by
      simpa [Nat.gcd_comm] using hg.symm
    rw [he]
  · exact Nat.dvd_setGcd_iff.mpr (fun u hu => DigitFrobenius.out_dvd hb hu)

private theorem DigitFrobenius.out_closure {b n u : ℕ} (hb : 2 ≤ b)
    (hu : u ∈ AddSubmonoid.closure (DigitFrobenius.Out b n)) : u = 0 ∨ u ∈ DigitFrobenius.Out b n := by
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr hx
  | zero => exact Or.inl rfl
  | add x y hx hy ihx ihy =>
      rcases ihx with rfl | hx'
      · simpa using ihy
      rcases ihy with rfl | hy'
      · simpa using Or.inr hx'
      exact Or.inr (DigitFrobenius.out_add hb hx' hy')

private theorem DigitFrobenius.out_cofinite {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ T : ℕ, ∀ u ≥ T, 0 < u → Nat.gcd (b - 1) n ∣ u → u ∈ DigitFrobenius.Out b n := by
  obtain ⟨T, hT⟩ := Nat.exists_mem_closure_of_ge (DigitFrobenius.Out b n)
  refine ⟨T, fun u hu hu0 hdu => ?_⟩
  have h := DigitFrobenius.out_closure hb (hT u hu (by rwa [DigitFrobenius.out_setGcd hb hn]))
  exact h.resolve_left (by omega)

private theorem DigitFrobenius.reduce_tail {b n j k : ℕ} (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (e : ℕ) (he : n ≤ e) :
    ∃ i : Fin n, b ^ e ≡ b ^ (n + i.val) [MOD n] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : e < n + n
    · refine ⟨⟨e - n, by omega⟩, ?_⟩
      rw [Nat.add_sub_of_le he]
    · let earlier := e - (k - j)
      have hs : earlier + (k - j) = e := by dsimp [earlier]; omega
      obtain ⟨i, hi⟩ := ih earlier (by dsimp [earlier]; omega) (by dsimp [earlier]; omega)
      have hstep := DigitFrobenius.advance hjk.le hmod (e := earlier) (by dsimp [earlier]; omega)
      rw [hs] at hstep
      exact ⟨i, hstep.symm.trans hi⟩

private def DigitFrobenius.sumPowers (b : ℕ) (l : List ℕ) : ℕ :=
  (l.map (b ^ ·)).sum

private abbrev DigitFrobenius.inTail (n : ℕ) (e : ℕ) : Prop := n ≤ e ∧ e < n + n

private theorem DigitFrobenius.to_powers {b n u : ℕ} (hn : 0 < n)
    (hu : u ∈ DigitFrobenius.Out b n) :
    ∃ l : List ℕ, l.length = u ∧ (∀ e ∈ l, DigitFrobenius.inTail n e) ∧
      n ∣ DigitFrobenius.sumPowers b l := by
  obtain ⟨_, N, _, hN, hsum⟩ := hu
  obtain ⟨l, hl, hs⟩ := DigitFrobenius.expand b (Nat.digits b N)
  rw [Nat.ofDigits_digits] at hs
  obtain ⟨j, k, hjk, hk, hcycle⟩ := DigitFrobenius.cycle b n hn
  choose i hi using fun e => DigitFrobenius.reduce_tail hjk hk hcycle (n + e) (by omega)
  let exp := fun e : ℕ => n + (i e).val
  refine ⟨l.map exp, by simpa [hl] using hsum, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (i e).isLt _⟩
  · have hmod := DigitFrobenius.sum_mod l (fun e => b ^ (n + e)) (fun e => b ^ exp e) hi
    have hm (l : List ℕ) : (l.map (fun e => b ^ (n + e))).sum =
        b ^ n * (l.map (b ^ ·)).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, pow_add b n a, Nat.mul_add]
    rw [hm, hs] at hmod
    simpa [DigitFrobenius.sumPowers, List.map_map, Function.comp_def] using
      (hmod.dvd_iff (dvd_refl n)).mp (dvd_mul_of_dvd_right hN (b ^ n))

private theorem DigitFrobenius.from_powers {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (l : List ℕ) (hl : 0 < l.length) (hdiv : n ∣ DigitFrobenius.sumPowers b l) :
    l.length ∈ DigitFrobenius.Out b n := by
  obtain ⟨j, k, hjk, hk, hcycle⟩ := DigitFrobenius.cycle b n hn
  obtain ⟨W, hWdigits, hW⟩ := DigitFrobenius.realize (by omega) hjk hk hcycle l
  have hdvd : n ∣ W :=
    (hW.dvd_iff (dvd_refl n)).mpr (dvd_mul_of_dvd_right hdiv _)
  have hbound := Nat.sum_le_ofDigits (Nat.digits b W) (by omega : 1 ≤ b)
  rw [Nat.ofDigits_digits, hWdigits] at hbound
  exact ⟨hl, W, lt_of_lt_of_le hl hbound, hdvd, hWdigits⟩

private theorem DigitFrobenius.shorter (b n a : ℕ) (hn : 0 < n) (ha : 0 < a)
    (l : List ℕ) (hl : n * a ≤ l.length) :
    ∃ m : List ℕ, m.length < l.length ∧ (∀ e ∈ m, e ∈ l) ∧
      m.length ≡ l.length [MOD a] ∧
      DigitFrobenius.sumPowers b m ≡ DigitFrobenius.sumPowers b l [MOD n] := by
  let initial (i : Fin (l.length + 1)) := l.take i.val
  let state (i : Fin (l.length + 1)) : Fin n × Fin a :=
    (⟨DigitFrobenius.sumPowers b (initial i) % n, Nat.mod_lt _ hn⟩,
      ⟨(initial i).length % a, Nat.mod_lt _ ha⟩)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simpa using hl)
  have cut (i j : Fin (l.length + 1)) (hij : i.val < j.val) (heq : state i = state j) :
      ∃ m : List ℕ, m.length < l.length ∧ (∀ e ∈ m, e ∈ l) ∧
        m.length ≡ l.length [MOD a] ∧
        DigitFrobenius.sumPowers b m ≡ DigitFrobenius.sumPowers b l [MOD n] := by
    have hs := congrArg (fun p : Fin n × Fin a => p.1.val) heq
    have ht := congrArg (fun p : Fin n × Fin a => p.2.val) heq
    change DigitFrobenius.sumPowers b (l.take i.val) ≡
      DigitFrobenius.sumPowers b (l.take j.val) [MOD n] at hs
    change (l.take i.val).length ≡ (l.take j.val).length [MOD a] at ht
    let m := l.take i.val ++ l.drop j.val
    have hil : i.val ≤ l.length := by omega
    have hjl : j.val ≤ l.length := by omega
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · simp only [m, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hil]
      omega
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · have hm := ht.add (Nat.ModEq.refl (l.drop j.val).length)
      rw [← List.length_append, ← List.length_append, List.take_append_drop] at hm
      exact hm
    · have hm := hs.add (Nat.ModEq.refl (DigitFrobenius.sumPowers b (l.drop j.val)))
      have happ (p q : List ℕ) : DigitFrobenius.sumPowers b (p ++ q) =
          DigitFrobenius.sumPowers b p + DigitFrobenius.sumPowers b q := by
        simp [DigitFrobenius.sumPowers]
      rw [← happ, ← happ, List.take_append_drop] at hm
      exact hm
  have hd : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hd with h | h
  · exact cut i j h heq
  · exact cut j i h heq.symm

private theorem DigitFrobenius.compress (b n a : ℕ) (hn : 0 < n) (ha : 0 < a)
    (l : List ℕ) (h : ∀ e ∈ l, DigitFrobenius.inTail n e)
    (hdvd : n ∣ DigitFrobenius.sumPowers b l) :
    ∃ m : List ℕ, m.length < n * a ∧ (∀ e ∈ m, DigitFrobenius.inTail n e) ∧
      m.length ≡ l.length [MOD a] ∧ n ∣ DigitFrobenius.sumPowers b m := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h length ih =>
    by_cases hsmall : l.length < n * a
    · exact ⟨l, hsmall, h, hlen ▸ Nat.ModEq.refl l.length, hdvd⟩
    · obtain ⟨m, hm, hsub, hlenmod, hsum⟩ :=
        DigitFrobenius.shorter b n a hn ha l (Nat.le_of_not_gt hsmall)
      have hdivm := (hsum.dvd_iff (dvd_refl n)).mpr hdvd
      obtain ⟨result, hr, htail, hmod, hdiv⟩ := ih m.length (by omega) m
        (fun e he => h e (hsub e he)) hdivm rfl
      exact ⟨result, hr, htail, hmod.trans (hlen ▸ hlenmod), hdiv⟩

private theorem DigitFrobenius.large (b n u : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hdu : Nat.gcd (b - 1) n ∣ u) (hu : 0 < u)
    (hlarge : n * DigitFrobenius.digitSum b n ≤ u) :
    u ∈ DigitFrobenius.Out b n := by
  let a := DigitFrobenius.digitSum b n
  have ha : 0 < a := DigitFrobenius.sum_pos (by omega)
  obtain ⟨threshold, ht⟩ := DigitFrobenius.out_cofinite hb hn
  let v := u + a * ((Nat.gcd (b - 1) n) * threshold)
  have hv : threshold ≤ v := by
    have hd : 0 < Nat.gcd (b - 1) n := Nat.gcd_pos_of_pos_right _ (by omega)
    have hmul := Nat.mul_le_mul_right threshold (Nat.succ_le_of_lt (Nat.mul_pos ha hd))
    have hle : threshold ≤ a * ((Nat.gcd (b - 1) n) * threshold) := by
      simpa [Nat.mul_assoc] using hmul
    exact hle.trans (Nat.le_add_left _ _)
  have hvOut := ht v hv (by dsimp [v]; omega)
    (dvd_add hdu (by rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  obtain ⟨l, hl, htail, hdiv⟩ := DigitFrobenius.to_powers (by omega) hvOut
  obtain ⟨m, hm, _, hlen, hdivm⟩ := DigitFrobenius.compress b n a (by omega) ha l htail hdiv
  have hlen' : m.length ≡ u [MOD a] := by
    rw [hl] at hlen
    have hz : a * ((Nat.gcd (b - 1) n) * threshold) ≡ 0 [MOD a] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hvmod : v ≡ u [MOD a] := by
      simpa only [v, add_zero] using (Nat.ModEq.refl u).add hz
    exact hlen.trans hvmod
  have hle : m.length ≤ u := by change n * a ≤ u at hlarge; omega
  obtain ⟨q, hq⟩ : a ∣ u - m.length := by
    apply (Nat.left_modEq_add_iff (a := m.length)).mp
    rwa [Nat.add_sub_of_le hle]
  have huEq : m.length + a * q = u := by
    rw [← hq, Nat.add_sub_of_le hle]
  obtain ⟨base, hbaseLen, _, hbaseDiv⟩ :=
    DigitFrobenius.to_powers (by omega : 0 < n) (DigitFrobenius.out_self (b := b) hn)
  have repeatExists (q : ℕ) :
      ∃ p : List ℕ, p.length = a * q ∧ n ∣ DigitFrobenius.sumPowers b p := by
    induction q with
    | zero => exact ⟨[], by simp, by simp [DigitFrobenius.sumPowers]⟩
    | succ q ih =>
      obtain ⟨p, hplen, hpdiv⟩ := ih
      refine ⟨p ++ base, by simp [hplen, hbaseLen, Nat.mul_succ, a], ?_⟩
      simpa [DigitFrobenius.sumPowers] using dvd_add hpdiv hbaseDiv
  obtain ⟨p, hpLen, hpDiv⟩ := repeatExists q
  have hfinal : (m ++ p).length = u := by simp [hpLen, huEq]
  rw [← hfinal]
  apply DigitFrobenius.from_powers hb (by omega)
  · rwa [hfinal]
  · simpa [DigitFrobenius.sumPowers] using dvd_add hdivm hpDiv

private def DigitFrobenius.next (bn : ℕ × ℕ) (prev : List ℕ) : List ℕ :=
  let (b, n) := bn
  let sums := prev.flatMap (fun q => (List.range n).map (fun i => (q + b ^ (n + i)) % n))
  (List.range n).filter (fun r => decide (r ∈ sums))

private def DigitFrobenius.reachable (bn : ℕ × ℕ) (u : ℕ) : List ℕ :=
  u.rec [0] fun _ prev => DigitFrobenius.next bn prev

private theorem DigitFrobenius.next_primrec : Primrec₂ DigitFrobenius.next := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have range : Primrec (fun x : (ℕ × ℕ) × List ℕ => List.range x.1.2) :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)
  let P := (ℕ × ℕ) × List ℕ
  have residues : Primrec₂ (fun (x : P × ℕ) (i : ℕ) =>
      (x.2 + x.1.1.1 ^ (x.1.1.2 + i)) % x.1.1.2) := by
    apply Primrec.nat_mod.comp₂
    · apply Primrec.nat_add.comp₂ (Primrec.snd.comp₂ Primrec₂.left)
      apply power.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))
      exact Primrec.nat_add.comp₂
        (Primrec.snd.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left))) Primrec₂.right
    · exact Primrec.snd.comp₂ (Primrec.fst.comp₂ (Primrec.fst.comp₂ Primrec₂.left))
  have sums : Primrec (fun x : P =>
      x.2.flatMap (fun q => (List.range x.1.2).map (fun i => (q + x.1.1 ^ (x.1.2 + i)) % x.1.2))) :=
    Primrec.list_flatMap Primrec.snd (Primrec.list_map (range.comp Primrec.fst) residues).to₂
  have mem : PrimrecRel (fun (r : ℕ) (l : List ℕ) => r ∈ l) :=
    ((Primrec.eq : PrimrecRel (@Eq ℕ)).exists_mem_list.swap).of_eq fun _ => by simp
  exact (mem.listFilter.comp range sums).to₂

private theorem DigitFrobenius.reachable_primrec : Primrec₂ DigitFrobenius.reachable :=
  Primrec.nat_rec (Primrec.const [0])
    (DigitFrobenius.next_primrec.comp₂ Primrec₂.left (Primrec.snd.comp₂ Primrec₂.right))

private theorem DigitFrobenius.reachable_spec (b n u r : ℕ) (hn : 0 < n) :
    r ∈ DigitFrobenius.reachable (b, n) u ↔
      ∃ l : List ℕ, l.length = u ∧ (∀ e ∈ l, DigitFrobenius.inTail n e) ∧
        DigitFrobenius.sumPowers b l % n = r := by
  induction u generalizing r with
  | zero => simp [DigitFrobenius.reachable, DigitFrobenius.sumPowers, eq_comm]
  | succ u ih =>
    change r ∈ DigitFrobenius.next (b, n) (DigitFrobenius.reachable (b, n) u) ↔ _
    simp only [DigitFrobenius.next, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨_, q, ⟨l, hlen, htail, hsum⟩, i, hi, rfl⟩
      refine ⟨(n + i) :: l, by simp [hlen], ?_, ?_⟩
      · simpa using ⟨⟨Nat.le_add_right n i, by omega⟩, htail⟩
      · rw [← hsum]
        simp only [DigitFrobenius.sumPowers, List.map_cons, List.sum_cons]
        rw [Nat.add_mod, add_comm]
        simp
    · rintro ⟨l, hlen, htail, hsum⟩
      have hr : r < n := hsum ▸ Nat.mod_lt _ hn
      cases l with
      | nil => simp at hlen
      | cons e l =>
        have he := htail e (by simp)
        refine ⟨hr, DigitFrobenius.sumPowers b l % n,
          ⟨l, by simpa using hlen, fun x hx => htail x (List.mem_cons_of_mem _ hx), rfl⟩,
          e - n, by omega, ?_⟩
        rw [Nat.add_sub_of_le he.1, ← hsum]
        simp [DigitFrobenius.sumPowers, add_comm]

private theorem DigitFrobenius.out_iff (b n u : ℕ) (hb : 2 ≤ b) (hn : 0 < n) (hu : 0 < u) :
    u ∈ DigitFrobenius.Out b n ↔ 0 ∈ DigitFrobenius.reachable (b, n) u := by
  rw [DigitFrobenius.reachable_spec b n u 0 hn]
  constructor
  · intro hout
    obtain ⟨l, hl, ht, hd⟩ := DigitFrobenius.to_powers hn hout
    exact ⟨l, hl, ht, Nat.mod_eq_zero_of_dvd hd⟩
  · rintro ⟨l, hl, _, hd⟩
    subst u
    exact DigitFrobenius.from_powers hb hn l hu (Nat.dvd_of_mod_eq_zero hd)

private def DigitFrobenius.lastGap (bn : ℕ × ℕ) (bound : ℕ) : ℕ :=
  bound.rec 0 (fun u prev => if 0 ∈ DigitFrobenius.reachable bn (u + 1) then prev else u + 1)

private theorem DigitFrobenius.lastGap_primrec : Primrec₂ DigitFrobenius.lastGap := by
  have heq : PrimrecPred (fun x : ℕ => x = 0) :=
    (Primrec.eq : PrimrecRel (@Eq ℕ)).comp Primrec.id (Primrec.const 0)
  have hmem : PrimrecPred (fun l : List ℕ => 0 ∈ l) :=
    heq.exists_mem_list.of_eq (by simp)
  have hsucc : Primrec (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have step : Primrec₂ (fun (bn : ℕ × ℕ) (x : ℕ × ℕ) =>
      if 0 ∈ DigitFrobenius.reachable bn (x.1 + 1) then x.2 else x.1 + 1) :=
    (Primrec.ite (hmem.comp (DigitFrobenius.reachable_primrec.comp Primrec.fst hsucc))
      (Primrec.snd.comp Primrec.snd) hsucc).to₂
  exact Primrec.nat_rec (Primrec.const 0) step

private theorem DigitFrobenius.lastGap_spec (bn : ℕ × ℕ) (bound : ℕ) :
    let F := DigitFrobenius.lastGap bn bound
    F ≤ bound ∧ (0 < F → 0 ∉ DigitFrobenius.reachable bn F) ∧
      (∀ u : ℕ, 0 < u → u ≤ bound → 0 ∉ DigitFrobenius.reachable bn u → u ≤ F) := by
  induction bound with
  | zero =>
    refine ⟨le_rfl, fun h => (Nat.lt_irrefl 0 h).elim, fun u hu hub _ => ?_⟩
    omega
  | succ k ih =>
    have unfoldStep : DigitFrobenius.lastGap bn (k + 1) =
        if 0 ∈ DigitFrobenius.reachable bn (k + 1) then DigitFrobenius.lastGap bn k else k + 1 :=
      rfl
    dsimp only at ih ⊢
    rw [unfoldStep]
    by_cases h : 0 ∈ DigitFrobenius.reachable bn (k + 1)
    · rw [ite_eq_left h]
      refine ⟨ih.1.trans (Nat.le_succ _), ih.2.1, fun u hup hub hgap => ih.2.2 u hup ?_ hgap⟩
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hub (fun he => hgap (he ▸ h)))
    · rw [ite_eq_right h]
      exact ⟨le_rfl, fun _ => h, fun _ _ hub _ => hub⟩

private def DigitFrobenius.value (bn : ℕ × ℕ) : ℕ :=
  DigitFrobenius.lastGap bn (bn.2 * bn.2)

private theorem DigitFrobenius.one_gap {b n : ℕ} (p : ℕ)
    (hp : p.Prime) (hpn : p ∣ n) (hpb : ¬ p ∣ b) : 1 ∉ DigitFrobenius.Out b n := by
  rintro ⟨_, N, _, hdvd, hsum⟩
  obtain ⟨l, hl, hN⟩ := DigitFrobenius.expand b (Nat.digits b N)
  rw [hsum] at hl
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hl
  simp [Nat.ofDigits_digits] at hN
  exact hpb (hp.dvd_of_dvd_pow (hN ▸ hpn.trans hdvd))

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨DigitFrobenius.value, ?_, ?_⟩
  · exact (DigitFrobenius.lastGap_primrec.comp Primrec.id
      (Primrec.nat_mul.comp Primrec.snd Primrec.snd)).to_comp
  · rintro b n hb hn hg ⟨p, hp, hpn, hpb⟩
    change 0 < DigitFrobenius.value (b, n) ∧ DigitFrobenius.value (b, n) ∉ DigitFrobenius.Out b n ∧ _
    have hn' : 0 < n := hn
    have h1 : 0 ∉ DigitFrobenius.reachable (b, n) 1 :=
      fun hm => DigitFrobenius.one_gap p hp hpn hpb ((DigitFrobenius.out_iff b n 1 hb hn' (by decide)).mpr hm)
    have hbound : 1 ≤ n * n := Nat.mul_pos hn' hn'
    have hspec := DigitFrobenius.lastGap_spec (b, n) (n * n)
    have hpos : 0 < DigitFrobenius.value (b, n) := hspec.2.2 1 (by decide) hbound h1
    refine ⟨hpos, fun hout => hspec.2.1 hpos ((DigitFrobenius.out_iff _ _ _ hb hn' hpos).mp hout),
      fun u hu hgap => ?_⟩
    have hsum := Nat.sum_le_ofDigits (Nat.digits b n) (by omega : 1 ≤ b)
    rw [Nat.ofDigits_digits] at hsum
    have huBound : u ≤ n * n := by
      by_contra! huLarge
      apply hgap
      apply DigitFrobenius.large b n u hb hn (by simp [hg]) hu
      exact (Nat.mul_le_mul_left n hsum).trans (Nat.le_of_lt huLarge)
    exact hspec.2.2 u hu huBound (fun hm => hgap ((DigitFrobenius.out_iff b n u hb hn' hu).mpr hm))
