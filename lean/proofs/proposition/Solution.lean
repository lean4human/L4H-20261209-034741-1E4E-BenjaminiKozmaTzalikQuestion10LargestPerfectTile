import Target
import Mathlib

open Finset BKTPerfectTile

abbrev PT.V (d : ℕ) := Fin d → ℤ

noncomputable def PT.shift {d p : ℕ} (a : PT.V d) :
    Module.End (ZMod p) (PT.V d → ZMod p) where
  toFun f x := f (x - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem PT.power {d p : ℕ} [Fact p.Prime] (A : Finset (PT.V d)) :
    (∑ a ∈ A, PT.shift (p := p) a) ^ p =
      ∑ a ∈ A, PT.shift (p := p) (p • a) := by
  classical
  have hp : p.Prime := Fact.out
  have hpow (a : PT.V d) (n : ℕ) :
      PT.shift (p := p) a ^ n = PT.shift (n • a) := by
    induction n with
    | zero =>
      ext f x
      change f x = f (x - 0 • a)
      simp
    | succ n ih =>
      rw [pow_succ, ih]
      ext f x
      change f (x - n • a - a) = f (x - (n + 1) • a)
      rw [succ_nsmul, sub_add_eq_sub_sub]
  have zero : (p : Module.End (ZMod p) (PT.V d → ZMod p)) = 0 := by
    rw [← nsmul_one]
    ext f x
    simp [nsmul_eq_mul]
  induction A using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a A ha ih =>
    have com : Commute (PT.shift (p := p) a) (∑ b ∈ A, PT.shift b) := by
      apply Commute.sum_right
      intro b _
      show PT.shift (p := p) a * PT.shift b = PT.shift b * PT.shift a
      ext f x
      change f (x - a - b) = f (x - b - a)
      rw [sub_right_comm]
    rw [sum_insert ha, sum_insert ha, Commute.add_pow_prime_eq hp com, zero, ih, hpow]
    simp

theorem PT.periods {d p : ℕ} [Fact p.Prime] (A : Finset (PT.V d)) (ca : A.card = p)
    (tile : Tiles (A : Set (PT.V d))) :
    ∃ H : AddSubgroup (PT.V d), ∀ a ∈ A, ∀ b ∈ A,
      (p : ℤ) • (a - b) ∈ H ∧ (a - b ∈ H → a = b) := by
  classical
  obtain ⟨T, ht⟩ := tile
  have hp : p.Prime := Fact.out
  let f : PT.V d → ZMod p := fun x => if x ∈ T then 1 else 0
  let M := ∑ a ∈ A, PT.shift (p := p) a
  have one : M f = fun _ => 1 := by
    funext x
    obtain ⟨t,⟨tT,ta⟩,uniq⟩ := ht x
    unfold M
    rw [LinearMap.sum_apply,Finset.sum_apply]
    rw [sum_eq_single_of_mem (x-t) ta]
    · change f (x - (x - t)) = 1
      simp [f,tT]
    intro b hb ne
    change f (x-b) = 0
    have hh : x-b ∉ T := by
      intro h
      have e := uniq (x-b) ⟨h,by simpa using hb⟩
      exact ne (by rw [← e,sub_sub_cancel])
    simp [f,hh]
  have two : (M ^ 2) f = 0 := by
    rw [pow_two,Module.End.mul_apply,one]
    funext x
    unfold M
    rw [LinearMap.sum_apply,Finset.sum_apply]
    change (∑ _a ∈ A, (1 : ZMod p)) = 0
    simp [ca]
  have allp : (∑ a ∈ A, PT.shift (p := p) (p • a)) f = 0 := by
    rw [← PT.power]
    change (M ^ p) f = 0
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hp.two_le
    conv_lhs => arg 1; arg 2; rw [hn,add_comm]
    rw [pow_add,Module.End.mul_apply,two,map_zero]
  have move (a : PT.V d) (ha : a ∈ A) (b : PT.V d) (hb : b ∈ A)
      (t : PT.V d) (tT : t ∈ T) : t + (p : ℤ) • (a-b) ∈ T := by
    let x := t + p • a
    let S := A.filter fun u => x - p • u ∈ T
    have h := congrFun allp x
    rw [LinearMap.sum_apply,Finset.sum_apply] at h
    change (∑ u ∈ A, if x - p • u ∈ T then (1 : ZMod p) else 0) = 0 at h
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
    have dvd : p ∣ S.card := (ZMod.natCast_eq_zero_iff _ _).mp h
    have sa : a ∈ S := mem_filter.mpr ⟨ha,by simpa [x] using tT⟩
    have e : S = A := eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [ca]; exact Nat.le_of_dvd (card_pos.mpr ⟨a,sa⟩) dvd)
    have sb : b ∈ S := e.symm ▸ hb
    simpa [x,smul_sub,← sub_eq_add_neg,add_sub_assoc] using (mem_filter.mp sb).2
  let H : AddSubgroup (PT.V d) :=
    { carrier := {v | ∀ t, t ∈ T ↔ t + v ∈ T}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb t
        rw [← add_assoc]
        exact (ha t).trans (hb _)
      neg_mem' := by
        intro a ha t
        simpa using (ha (t + -a)).symm }
  refine ⟨H,fun a ha b hb => ⟨?_,?_⟩⟩
  · intro t
    refine ⟨move a ha b hb t, fun ht' => ?_⟩
    have h := move b hb a ha _ ht'
    rw [← neg_sub a b,smul_neg,add_neg_cancel_right] at h
    exact h
  · intro h
    obtain ⟨t,⟨tT,_⟩,_⟩ := ht 0
    obtain ⟨u,_,uniq⟩ := ht (t+a)
    have h1 := uniq t ⟨tT,by simpa using ha⟩
    have h2 := uniq (t+(a-b)) ⟨(h t).mp tT, by
      rw [add_sub_add_left_eq_sub,sub_sub_cancel]; exact hb⟩
    exact sub_eq_zero.mp (add_left_cancel ((h2.trans h1.symm).trans (add_zero t).symm))

-- Divide a coordinate by the common divisor so that a pivot survives modulo p.
theorem PT.pivot {α : Type} (s : Finset α) (v : α → ℤ)
    (p : ℕ) (hp : p.Prime) (nonzero : ∃ x ∈ s, v x ≠ 0) :
    ∃ (u : α → ℤ) (g : ℤ), (∀ x ∈ s, v x = u x * g) ∧
      ∃ a ∈ s, ¬ (p : ℤ) ∣ u a := by
  let g := s.gcd v
  let u := fun x => v x / g
  have div (x) (hx : x ∈ s) : v x = u x * g :=
    (Int.ediv_mul_cancel (Finset.gcd_dvd hx)).symm
  refine ⟨u,g,div,?_⟩
  by_contra! bad
  have dg : (p : ℤ) * g ∣ g := by
    apply Finset.dvd_gcd
    intro x hx
    rw [div x hx]
    exact mul_dvd_mul (bad x hx) dvd_rfl
  have ng : g ≠ 0 := by
    obtain ⟨x,hx,hv⟩ := nonzero
    intro h
    exact hv (by rw [div x hx,h,mul_zero])
  obtain ⟨k,hk⟩ := dg
  have eq : (1 : ℤ) = p * k := mul_right_cancel₀ ng (by
    calc
      1 * g = g := one_mul _
      _ = _ := hk
      _ = _ := by ring)
  have d : (p : ℤ) ∣ 1 := ⟨k,eq⟩
  have : p ∣ 1 := by exact_mod_cast d
  exact hp.not_dvd_one this

theorem PT.cancel {d p : ℕ} (hp : p.Prime) (H : AddSubgroup (PT.V d))
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (v : PT.V d)
    (h₁ : c • v ∈ H) (h₂ : (p : ℤ) • v ∈ H) : v ∈ H := by
  have h : (p : ℤ).gcd c = 1 := by
    have hn : ¬ p ∣ c.natAbs := by
      intro hd
      exact hc (Int.natAbs_dvd_natAbs.mp (by simpa using hd))
    simpa [Int.gcd] using (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
  have eq := Int.gcd_eq_gcd_ab (p : ℤ) c
  rw [h, Nat.cast_one] at eq
  have z := H.add_mem (H.zsmul_mem h₂ ((p : ℤ).gcdA c))
    (H.zsmul_mem h₁ ((p : ℤ).gcdB c))
  rw [smul_smul, smul_smul, ← add_smul, mul_comm _ (p : ℤ), mul_comm _ c, ← eq,
    one_smul] at z
  exact z

-- At most one pivot per coordinate is needed to force a collision.
theorem PT.collision {d p : ℕ} (hp : p.Prime) (J : Finset (Fin d))
    (s : Finset (PT.V d)) (v : PT.V d → PT.V d)
    (hzero : ∀ x ∈ s, ∀ i ∉ J, v x i = 0)
    (many : p ^ J.card < s.card) :
    ∃ (W : Finset (PT.V d)), W ⊆ s ∧ W.card ≤ J.card + 2 ∧
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧
        ∀ H : AddSubgroup (PT.V d), (∀ a ∈ W, (p : ℤ) • v a ∈ H) →
          v x - v y ∈ H := by
  classical
  induction J using Finset.induction_on generalizing s v with
  | empty =>
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by simpa using many)
    refine ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy), by simp [ne], x,by simp,y,by simp,ne,?_⟩
    intro H _
    have e : v x = v y := by
      funext i
      rw [hzero x hx i (by simp),hzero y hy i (by simp)]
    rw [e,sub_self]
    exact H.zero_mem
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_comm] at many
    rw [card_insert_of_notMem hi]
    by_cases nz : ∃ x ∈ s, v x i ≠ 0
    · obtain ⟨u,g,hu,a,ha,hc⟩ := PT.pivot s (fun x => v x i) p hp nz
      let w := fun x => u a • v x - u x • v a
      let col := fun x => (u x : ZMod p)
      let _ : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨c,_,hcsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := s) (t := univ) (f := col) (n := p ^ J.card)
        (fun _ _ => mem_univ _) (by simpa [ZMod.card] using many)
      let B := s.filter fun x => col x = c
      have sub : B ⊆ s := filter_subset _ _
      have z : ∀ x ∈ B, ∀ j ∉ J, w x j = 0 := by
        intro x hx j hj
        by_cases e : j = i
        · subst j
          simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu x (sub hx),hu a ha]
          ring
        · have h : j ∉ insert i J := by simp [hj,e]
          simp [w,hzero x (sub hx) j h,hzero a ha j h]
      obtain ⟨W,subW,cW,x,hx,y,hy,ne,f⟩ := ih B w z hcsize
      refine ⟨insert a W,insert_subset ha (subW.trans sub),?_,x,mem_insert_of_mem hx,
        y,mem_insert_of_mem hy,ne,?_⟩
      · have := card_insert_le a W
        omega
      intro H h
      have ha' := h a (mem_insert_self _ _)
      have m (b) (hb : b ∈ W) := h b (mem_insert_of_mem hb)
      have wf := f H (by
        intro b hb
        unfold w
        rw [smul_sub,smul_comm (p : ℤ) (u a),smul_comm (p : ℤ) (u b)]
        exact H.sub_mem (H.zsmul_mem (m b hb) _) (H.zsmul_mem ha' _))
      have same : (u x : ZMod p) = (u y : ZMod p) :=
        (mem_filter.mp (subW hx)).2.trans (mem_filter.mp (subW hy)).2.symm
      obtain ⟨k,hk⟩ : (p : ℤ) ∣ u x - u y :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,same,sub_self])
      apply PT.cancel hp H (u a) hc
      · have eq : u a • (v x - v y) = w x - w y + (u x - u y) • v a := by
          unfold w
          rw [smul_sub,sub_smul]
          abel
        rw [eq,hk,mul_comm (p : ℤ),mul_smul]
        exact H.add_mem wf (H.zsmul_mem ha' _)
      · rw [smul_sub]
        exact H.sub_mem (m x hx) (m y hy)
    · push Not at nz
      have z : ∀ x ∈ s, ∀ j ∉ J, v x j = 0 := by
        intro x hx j hj
        by_cases e : j = i
        · subst j; exact nz x hx
        exact hzero x hx j (by simp [e,hj])
      have sm : p ^ J.card < s.card :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.pos) many
      obtain ⟨W,subW,cW,h⟩ := ih s v z sm
      exact ⟨W,subW,by omega,h⟩

theorem PT.upper {d : ℕ} (hd : 2 ≤ d) (p : ℕ) (hp : p.Prime) (pd : d + 3 ≤ p)
    (S : Set (PT.V d)) (hs : BKTPerfectTile.Perfect S) : S.encard ≤ ↑(p^d : ℕ) := by
  classical
  by_contra! bad
  have le : ↑(p^d + 1 : ℕ) ≤ S.encard := by
    cases h : S.encard using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      rw [h] at bad
      exact_mod_cast Nat.succ_le_of_lt (show p^d < n by exact_mod_cast bad)
  obtain ⟨B,subB,cb⟩ := Set.exists_subset_encard_eq le
  let fb := Set.finite_of_encard_eq_coe cb
  let s := fb.toFinset
  have eq : (s : Set (PT.V d)) = B := fb.coe_toFinset
  have cs : s.card = p^d + 1 := by
    exact_mod_cast ((Set.encard_coe_eq_coe_finsetCard s).symm.trans ((congrArg Set.encard eq).trans cb))
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨W,sw,cw,x,hx,y,hy,ne,F⟩ := PT.collision hp univ s (fun a => a - o)
    (by simp) (by simp [cs])
  rw [card_univ,Fintype.card_fin] at cw
  have sz : (insert o W).card ≤ p := by have := card_insert_le o W; omega
  have ps : p ≤ s.card := by
    rw [cs]
    exact (Nat.le_self_pow (by omega : d ≠ 0) p).trans (Nat.le_succ _)
  obtain ⟨A,wA,aS,cA⟩ := exists_subsuperset_card_eq (insert_subset ho sw) sz ps
  have sub : (A : Set (PT.V d)) ⊆ S := by
    intro a h
    apply subB
    rw [← eq]
    exact aS h
  have inc : W ⊆ A := (subset_insert _ _).trans wA
  have aa := inc hx
  have bb := inc hy
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨H,e⟩ := PT.periods A cA (hs _ sub ⟨x,aa⟩)
  have v := F H (fun a h => (e a (inc h) o (wA (mem_insert_self _ _))).1)
  rw [sub_sub_sub_cancel_right] at v
  exact ne ((e x aa y bb).2 v)

theorem PT.best (d : ℕ) (hd : 2 ≤ d) : ∃ m, IsLargestSize d m := by
  classical
  obtain ⟨p,pd,hp⟩ := Nat.exists_infinite_primes (d+3)
  let C := {m : ℕ∞ | ∃ S : Set (PT.V d), BKTPerfectTile.Perfect S ∧ S.encard = m}
  have small : C ⊆ Set.Iic (↑(p^d : ℕ) : ℕ∞) := by
    rintro m ⟨S,hS,rfl⟩
    exact PT.upper hd p hp pd S hS
  have fin : C.Finite := by
    apply Set.Finite.subset (s := (fun n : ℕ => (n : ℕ∞)) '' Set.Iic (p^d))
      ((Set.finite_Iic _).image _)
    intro m hm
    have hu : m ≤ ↑(p^d : ℕ) := small hm
    have hn : m ≠ ⊤ := ne_top_of_le_ne_top (by simp) hu
    refine ⟨m.toNat,?_,ENat.natCast_toNat hn⟩
    change m.toNat ≤ p^d
    exact_mod_cast (show (↑m.toNat : ℕ∞) ≤ ↑(p^d : ℕ) by rw [ENat.natCast_toNat hn]; exact hu)
  have ne : C.Nonempty := by
    refine ⟨0,∅,?_,by simp⟩
    intro A h hA
    obtain ⟨x,hx⟩ := hA
    exact (h hx).elim
  obtain ⟨m,hm⟩ := fin.exists_maximalFor id C ne
  refine ⟨m,?_,hm.1⟩
  intro S hS
  exact le_of_not_gt fun h => h.not_ge (hm.2 (show S.encard ∈ C from ⟨S,hS,rfl⟩) h.le)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨fun d => if h : 2 ≤ d then Classical.choose (PT.best d h) else 0,?_⟩
  intro d hd
  simpa only [hd,dite_true] using Classical.choose_spec (PT.best d hd)
