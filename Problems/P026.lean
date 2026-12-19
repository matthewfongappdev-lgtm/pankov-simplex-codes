import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases


namespace P026

open scoped symmDiff

abbrev V (k : ℕ) := Fin k → ZMod 2
abbrev Coord (k : ℕ) := {x : V k // x ≠ 0}
abbrev Code (k : ℕ) := Submodule (ZMod 2) (Coord k → ZMod 2)

variable {k : ℕ}

/-- The permutation assigns each nonzero column exactly once. -/
def row (p : Equiv.Perm (Coord k)) (r : Fin k) (i : Coord k) : ZMod 2 :=
  (p i).val r

def IsSimplex (S : Code k) : Prop :=
  ∃ p : Equiv.Perm (Coord k), LinearIndependent (ZMod 2) (row p) ∧
    S = Submodule.span (ZMod 2) (Set.range (row p))

def blocks (S : Code k) : Set (Set (Coord k)) :=
  {A | ∃ w ∈ S, w ≠ 0 ∧ A = {i | w i = 1}}

def dualBlock (S : Code k) (i : Coord k) : Set (Set (Coord k)) :=
  {A ∈ blocks S | i ∈ A}

def lines (S : Code k) : Set (Set (Coord k)) :=
  {T | ∃ i j t : Coord k, T = {i, j, t} ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧
    dualBlock S i ≠ dualBlock S j ∧ dualBlock S i ≠ dualBlock S t ∧
    dualBlock S j ≠ dualBlock S t ∧
    dualBlock S i ∆ dualBlock S j = dualBlock S t}

def tbl : Fin 8 → V 3 := ![![0,0,0], ![0,1,0], ![1,0,0], ![0,0,1], ![1,0,1], ![0,1,1],
  ![1,1,1], ![1,1,0]]

def enc (x : V 3) : Fin 8 := Fin.ofNat 8 ((x 0).val + 2 * (x 1).val + 4 * (x 2).val : ℕ)

def F3 (x : V 3) : V 3 := tbl (enc x)

set_option maxRecDepth 100000 in
lemma F3_p1c : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2, ![a0,a1,a2] ≠ 0 → ![b0,b1,b2] ≠ 0 →
    ![a0,a1,a2] ≠ ![b0,b1,b2] →
    F3 ![a0,a1,a2] + F3 ![b0,b1,b2] + F3 (![a0,a1,a2] + ![b0,b1,b2]) ≠ 0 := by
  decide

noncomputable section
open Finset
abbrev B := ZMod 2

def gen (p : Equiv.Perm (Coord k)) : Code k :=
  Submodule.span B (Set.range (row p))

lemma indep (p : Equiv.Perm (Coord k)) : LinearIndependent B (row p) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  let u : Coord k := ⟨Pi.single i 1, by
    intro e
    simpa using congrFun e i⟩
  have he := congrFun h (p.symm u)
  simpa [sum_apply, row, u, Pi.single_apply] using he

lemma reprWord (p : Equiv.Perm (Coord k)) (w : Coord k → B) (hw : w ∈ gen p) :
    ∃ l : V k →ₗ[B] B, ∀ i, l (p i).val = w i := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,rfl⟩ := hx
    exact ⟨LinearMap.proj r, fun _ => rfl⟩
  | zero => exact ⟨0, fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    exact ⟨f+g, fun i => by simp [hf,hg]⟩
  | smul a x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨a • f, fun i => by simp [hf]⟩

lemma bits : ∀ a b c : B, ((a = 1 ∧ b ≠ 1 ∨ b = 1 ∧ a ≠ 1) ↔ c = 1) ↔ a+b=c := by
  decide

lemma triple (p : Equiv.Perm (Coord k)) (i j t : Coord k) :
    dualBlock (gen p) i ∆ dualBlock (gen p) j = dualBlock (gen p) t ↔
    (p i).val + (p j).val = (p t).val := by
  constructor
  · intro h
    funext r
    let w := row p r
    change w i + w j = w t
    by_cases hz : w = 0
    · simp [hz]
    have hm : {x | w x = 1} ∈ blocks (gen p) :=
      ⟨w, Submodule.subset_span (Set.mem_range_self r), hz, rfl⟩
    apply (bits _ _ _).mp
    simpa only [Set.mem_symmDiff, dualBlock, Set.mem_ofPred_eq, hm, true_and] using
      Set.ext_iff.mp h {x | w x = 1}
  · intro e
    ext A
    by_cases ha : A ∈ blocks (gen p)
    · obtain ⟨w,hw,hn,rfl⟩ := ha
      have hb : {x | w x = 1} ∈ blocks (gen p) := by
        exact ⟨w,hw,by assumption,rfl⟩
      obtain ⟨l,hl⟩ := reprWord p w hw
      simp only [Set.mem_symmDiff, dualBlock, Set.mem_ofPred_eq, hb, true_and, bits]
      rw [← hl, ← hl, ← hl, ← map_add, e]
    · simp [Set.mem_symmDiff, dualBlock, ha]

lemma zeroSum (p : Equiv.Perm (Coord k)) {T} (h : T ∈ lines (gen p)) :
    ∃ i j t : Coord k, T = {i,j,t} ∧ i ≠ j ∧ i ≠ t ∧ j ≠ t ∧
      (p i).val + (p j).val = (p t).val := by
  obtain ⟨i,j,t,rfl,a,b,c,_,_,_,d⟩ := h
  exact ⟨i,j,t,rfl,a,b,c,(triple p i j t).mp d⟩

lemma twice {M : Type} [AddCommGroup M] [Module B M] (x : M) : x+x=0 := by
  simpa using (add_smul (1 : B) 1 x).symm.trans (by rw [show (1:B)+1=0 by decide, zero_smul])

def Good (M : Type) [AddCommGroup M] [Module B M] : Prop :=
  ∃ f : Equiv.Perm M, f 0 = 0 ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → f x + f y ≠ f (x+y)) ∧
    ∀ l g : M →ₗ[B] B, (∀ x, l x = g (f x)) → ∀ x, l x = 0

lemma codes (h : Good (V k)) :
    ∃ S S' : Code k, IsSimplex S ∧ IsSimplex S' ∧ S ⊓ S' = ⊥ ∧ Disjoint (lines S) (lines S') := by
  classical
  obtain ⟨f,hf,h1,h2⟩ := h
  let p := Equiv.refl (Coord k)
  let q : Equiv.Perm (Coord k) := f.subtypeEquiv (fun x => by
    change x ≠ 0 ↔ f x ≠ 0
    rw [← hf, f.injective.ne_iff, hf])
  refine ⟨gen p, gen q, ⟨p,indep p,rfl⟩, ⟨q,indep q,rfl⟩, ?_, ?_⟩
  · apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨l,hl⟩ := reprWord p w hw.1
    obtain ⟨g,hg⟩ := reprWord q w hw.2
    have e : ∀ x, l x = g (f x) := by
      intro x
      by_cases hx : x = 0
      · simp [hx,hf]
      exact (hl ⟨x,hx⟩).trans (hg ⟨x,hx⟩).symm
    exact show w = 0 from (funext fun i => (hl i).symm.trans (h2 l g e _))
  · apply Set.disjoint_left.mpr
    intro T ht hu
    obtain ⟨i,j,t,rfl,a,b,c,d⟩ := zeroSum p ht
    obtain ⟨u,v,w,e,A,D,C,H⟩ := zeroSum q hu
    have E : ({i,j,t} : Finset _) = {u,v,w} := by
      apply Finset.coe_injective
      simpa using e
    have L := congrArg (fun s : Finset (Coord k) => ∑ x ∈ s, (q x).val) E
    simp [a,b,c,A,D,C,← add_assoc,H,twice] at L
    apply h1 i.val j.val i.property j.property (fun z => a (Subtype.ext z))
    change i.val + j.val = t.val at d
    rw [d]
    exact add_right_cancel (L.trans (twice (q t).val).symm)

lemma feasible : ∃ k : ℕ, 4 ≤ k := ⟨4,le_rfl⟩

lemma countCoord (k : ℕ) : Fintype.card (Coord k) = 2 ^ k - 1 := by
  simp [Coord, Fintype.card_subtype_compl, V, ZMod.card]

lemma transport {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (e : M ≃ₗ[B] N) (h : Good M) : Good N := by
  obtain ⟨f,h0,h1,h2⟩ := h
  refine ⟨(e.symm.toEquiv.trans f).trans e.toEquiv, by simp [h0], ?_, ?_⟩
  · intro x y hx hy hxy
    change e (f (e.symm x)) + e (f (e.symm y)) ≠ e (f (e.symm (x+y)))
    rw [← map_add, map_add e.symm, e.injective.ne_iff]
    exact h1 _ _ (by simpa) (by simpa) (e.symm.injective.ne hxy)
  · intro l g hl x
    have H := h2 (l.comp e.toLinearMap) (g.comp e.toLinearMap)
      (fun z => by simpa using hl (e z)) (e.symm x)
    simpa using H

section Field
variable {K : Type} [Field K] [Fintype K] [CharP K 2] [Algebra B K]

lemma cubePerm (n : ℕ) (hn : Fintype.card K = 2^(2*n+1)) :
    Function.Bijective (fun x : K => x^3) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  change x^3 = y^3 at he
  by_cases hy : y = 0
  · simp [hy] at he
    simp [he,hy]
  let z := x/y
  have hz : z^3 = 1 := by simp [z,div_pow,he,hy]
  have h4 : z^4 = z := by rw [show 4 = 3+1 by decide, pow_succ,hz,one_mul]
  have hpow : ∀ i : ℕ, z^(4^i) = z := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h4]
  have H := FiniteField.pow_card z
  rw [hn, pow_succ, pow_mul (2:ℕ), show (2:ℕ)^2 = 4 by decide, pow_mul, hpow] at H
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  exact (div_eq_one_iff_eq hy).mp (mul_left_cancel₀ hne (show z*z=z*1 by simpa [sq] using H))

lemma polar (x y : K) : (x+y)^3 = x^3+y^3+x*y*(x+y) := by
  have h : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (x*y*(x+y)) * h

lemma cubeLine (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    x^3+y^3 ≠ (x+y)^3 := by
  rw [polar]
  have ha : x+y ≠ 0 := fun e => hne (add_right_cancel (e.trans (twice y).symm))
  exact fun e => mul_ne_zero (mul_ne_zero hx hy) ha (add_left_cancel (e.symm.trans (add_zero _).symm))

lemma killCube (hc : Function.Bijective (fun x : K => x^3)) (a : K) (ha : a ≠ 0)
    (hb : a ≠ 1) (l g : K →ₗ[B] B) (h : ∀ x, l x = g (x^3)) : ∀ z, g z = 0 := by
  intro z
  have hd : a*(1+a) ≠ 0 := mul_ne_zero ha (fun e => hb
    (add_left_cancel (e.trans (twice (1:K)).symm)))
  obtain ⟨x,hx⟩ := hc.2 (z/(a*(1+a)))
  have eq : x*(x*a)*(x+x*a) = z := by
    calc
      _ = x^3*(a*(1+a)) := by ring
      _ = z := (eq_div_iff hd).mp hx
  have E := h (x+x*a)
  rw [map_add, h x, h (x*a), polar, eq, map_add, map_add] at E
  exact add_left_cancel (E.symm.trans (add_zero _).symm)

lemma oddGood (hc : Function.Bijective (fun x : K => x^3)) (a : K) (ha : a ≠ 0)
    (hb : a ≠ 1) : Good K := by
  refine ⟨Equiv.ofBijective _ hc, by change (0:K)^3 = 0; simp, cubeLine, ?_⟩
  intro l g h x
  exact (h x).trans (killCube hc a ha hb l g h _)

def first (c : K) (x : K × B) := if x.2 = 0 then c*x.1^3 else x.1^3

lemma mixed (hc : Function.Bijective (fun x : K => x^3)) (a x y : K) (hx : x ≠ 0) :
    (a^2+a)*x^3 + y^3 ≠ (x+y)^3 := by
  intro h
  let z := a+y/x
  have e : z^2+z+1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hx)
    rw [zero_mul]
    dsimp [z]
    field_simp
    grind
  have H : z^3 = 1 := by linear_combination (z-1)*e
  have hz : z = 1 := hc.1 (by simpa using H : z^3 = (1:K)^3)
  rw [hz,one_pow,twice,zero_add] at e
  exact one_ne_zero e

lemma firstLine (hc : Function.Bijective (fun x : K => x^3)) (a : K)
    (hc0 : a^2+a ≠ 0) (x y : K × B) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    first (a^2+a) x + first (a^2+a) y ≠ first (a^2+a) (x+y) := by
  have bit : ∀ b : B, b = 0 ∨ b = 1 := by decide
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl
  · have xx : x ≠ 0 := fun e => hx (Prod.ext e rfl)
    have yy : y ≠ 0 := fun e => hy (Prod.ext e rfl)
    simp only [first, Prod.fst_add, Prod.snd_add, zero_add, ite_true, ← mul_add]
    exact fun e => cubeLine x y xx yy (fun h => hne (Prod.ext h rfl)) (mul_left_cancel₀ hc0 e)
  · simpa [first] using mixed hc a x y (fun e => hx (Prod.ext e rfl))
  · simpa [first,add_comm] using mixed hc a y x (fun e => hy (Prod.ext e rfl))
  · have xx : x+y ≠ 0 := fun e => hne (Prod.ext (add_right_cancel (e.trans (twice y).symm)) rfl)
    simp only [first, Prod.fst_add, Prod.snd_add, one_ne_zero, ite_false, twice, ite_true]
    intro h
    apply mixed hc a (x+y) y xx
    rw [← h,add_assoc,twice,add_zero,add_assoc,twice,add_zero]

lemma sumField (a : K) (ha : a ≠ 0) (hb : a ≠ 1) : ∑ x : K, x = 0 := by
  have e : a * (∑ x : K, x) = ∑ x : K, x := by
    rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x => x)
  exact (mul_eq_zero.mp (show (a-1)*(∑ x : K, x) = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hb)

lemma evenGood (hc : Function.Bijective (fun x : K => x^3)) (a : K) (ha : a ≠ 0)
    (hb : a ≠ 1) : Good (K × B) := by
  classical
  let c := a^2+a
  have h0 : c ≠ 0 := by
    rw [show c = a*(a+1) by dsimp [c]; ring]
    exact mul_ne_zero ha (fun e => hb (add_right_cancel (e.trans (twice (1:K)).symm)))
  obtain ⟨b,he⟩ := hc.2 c
  change b^3 = c at he
  let u : K × B := (1,0)
  let v : K × B := (b,1)
  let f := fun x : K × B => (first c x,x.2)
  have hf : Function.Bijective f := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    have hij : i = j := congrArg Prod.snd e
    subst j
    have H := congrArg Prod.fst e
    refine Prod.ext ?_ rfl
    apply hc.1
    by_cases hi : i = 0
    · exact mul_left_cancel₀ h0 (by simpa [f, first, hi] using H : c*x^3=c*y^3)
    · simpa [f, first, hi] using H
  let F := (Equiv.swap u v).trans (Equiv.ofBijective f hf)
  have fstF (x : K × B) : (F x).1 = first c x := by
    change first c (Equiv.swap u v x) = _
    by_cases hu : x = u
    · rw [hu,Equiv.swap_apply_left]; simp [first,u,v,he]
    by_cases hv : x = v
    · rw [hv,Equiv.swap_apply_right]; simp [first,u,v,he]
    rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  have slice (x : K) : F (x,0) = (c*x^3, if x = 1 then 1 else 0) := by
    apply Prod.ext
    · rw [fstF]; simp [first]
    · change (Equiv.swap u v (x,0)).2 = _
      by_cases h : x = 1
      · subst x
        change (Equiv.swap u v u).2 = _
        rw [Equiv.swap_apply_left]; simp [v]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [u,h]) (by simp [v])]
      simp [h]
  refine ⟨F, ?_, fun x y hx hy hxy e => firstLine hc a h0 x y hx hy hxy
    (by simpa only [Prod.fst_add, fstF] using congrArg Prod.fst e), ?_⟩
  · change F (0,0) = (0,0)
    simp [slice]
  intro l g h
  have hs : (∑ x : K, c*x^3) = 0 := by
    rw [← Finset.mul_sum, show (∑ x : K, x^3) = ∑ x : K, x from
      Equiv.sum_comp (Equiv.ofBijective _ hc) (fun x => x), sumField a ha hb, mul_zero]
  have hg : g (0,1) = 0 := by
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun (x : K) _ => h (x,0))
    simp_rw [slice] at H
    have pair (u : K → K) (v : K → B) :
        (∑ x, (u x,v x)) = (∑ x, u x, ∑ x, v x) := by
      exact Prod.ext (map_sum (LinearMap.fst B K B) _ _) (map_sum (LinearMap.snd B K B) _ _)
    rw [← map_sum, ← map_sum, pair, pair, hs, sumField a ha hb] at H
    simpa [show ((0:K),(0:B)) = 0 from rfl] using H.symm
  let L : K →ₗ[B] B := l.comp (LinearMap.inl B K B)
  let G : K →ₗ[B] B := (g.comp (LinearMap.inl B K B)).comp (LinearMap.mulLeft B c)
  have HH : ∀ x, L x = G (x^3) := by
    intro x
    change l (x,0) = g (c*x^3,0)
    rw [h,slice]
    split
    · rw [show (c*x^3,(1:B)) = (c*x^3,0)+(0,1) by simp, map_add,hg,add_zero]
    · rfl
  have gz (x : K) : g (x,0) = 0 := by
    have E : g (c*(x/c),0) = 0 := killCube hc a ha hb L G HH (x/c)
    rwa [mul_div_cancel₀ _ h0] at E
  intro x
  rw [h]
  generalize F x = y
  obtain ⟨w,i⟩ := y
  rw [show (w,i) = (w,0)+(0,i) by simp,map_add,gz,zero_add]
  rcases (show ∀ j : B, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · exact map_zero g
  · exact hg

end Field

lemma allGood (k : ℕ) (hk : 4 ≤ k) : Good (V k) := by
  classical
  let n := (k-1)/2
  let m := 2*n+1
  have hm : m ≠ 0 := by unfold m; omega
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = 2^m := by
    rw [@Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, GaloisField.finrank 2 hm]
  have dim : Module.finrank B K = m := GaloisField.finrank 2 hm
  have big : 2 < Fintype.card K := by
    rw [card]
    exact lt_of_eq_of_lt (by decide : 2 = 2^1)
      (Nat.pow_lt_pow_right (by decide) (by unfold m n; omega))
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0,1} : Finset K).card < (univ : Finset K).card by simpa using big)
  have h : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
  have hc := cubePerm n card
  by_cases e : k = m
  · refine transport ?_ (oddGood hc a h.1 h.2)
    exact LinearEquiv.ofFinrankEq _ _ (by simp [V,dim,e])
  · refine transport ?_ (evenGood hc a h.1 h.2)
    exact LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod,dim]
      simp [V]
      unfold m n at *
      omega)

abbrev standard (k : ℕ) := gen (Equiv.refl (Coord k))

lemma dualInj : Function.Injective (dualBlock (standard k)) := by
  intro i j h
  apply Subtype.ext
  funext r
  let w := row (Equiv.refl (Coord k)) r
  change w i = w j
  by_cases hw : w = 0
  · simp [hw]
  have hm : {x | w x = 1} ∈ blocks (standard k) :=
    ⟨w, Submodule.subset_span (Set.mem_range_self r), hw, rfl⟩
  apply (show ∀ a b : B, (a = 1 ↔ b = 1) → a = b by decide)
  simpa only [dualBlock, Set.mem_ofPred_eq, hm, true_and] using
    Set.ext_iff.mp h {x | w x = 1}

lemma throughPair (i j : Coord k) (hij : i ≠ j) :
    ∃! T, T ∈ lines (standard k) ∧ i ∈ T ∧ j ∈ T := by
  have hn : i.val + j.val ≠ 0 := fun e => hij (Subtype.ext (add_right_cancel (e.trans (twice j.val).symm)))
  let t : Coord k := ⟨_,hn⟩
  have hi : i ≠ t := by
    intro e
    have H : i.val = i.val + j.val := congrArg Subtype.val e
    exact j.property (add_left_cancel (H.symm.trans (add_zero _).symm))
  have hj : j ≠ t := by
    intro e
    have H : j.val = i.val + j.val := congrArg Subtype.val e
    exact i.property (add_right_cancel (H.symm.trans (zero_add _).symm))
  refine ⟨{i,j,t}, ⟨⟨i,j,t,rfl,hij,hi,hj,dualInj.ne hij,dualInj.ne hi,dualInj.ne hj,
    (triple (Equiv.refl _) i j t).mpr rfl⟩, by simp, by simp⟩, ?_⟩
  rintro T ⟨h,hu,hv⟩
  obtain ⟨x,y,z,rfl,_,_,_,e⟩ := zeroSum (Equiv.refl _) h
  change x.val + y.val = z.val at e
  have f : x.val + z.val = y.val := by rw [← e,← add_assoc,twice,zero_add]
  have g : y.val + z.val = x.val := by rw [← e, add_comm x.val,← add_assoc,twice,zero_add]
  have ht : i.val + j.val = t.val := rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have inj : ∀ a b : Coord k, a.val = b.val → a=b := fun _ _ => Subtype.ext
  grind [add_comm]

lemma countLines (k : ℕ) :
    (lines (standard k)).ncard * 6 = (2^k-1) * (2^k-1) - (2^k-1) := by
  classical
  let L := (lines (standard k)).toFinset
  let P := (univ : Finset (Coord k)).offDiag
  let f : Set (Coord k) → Coord k × Coord k → ℕ := fun (T : Set (Coord k)) (p : Coord k × Coord k) =>
    if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0
  have left (T) (h : T ∈ L) : ∑ p ∈ P, f T p = 6 := by
    have ht : T ∈ lines (standard k) := by simpa [L] using h
    obtain ⟨i,j,t,rfl,a,b,c,_⟩ := zeroSum (Equiv.refl _) ht
    unfold f
    have E : P.filter (fun p => p.1 ∈ ({i,j,t} : Set _) ∧ p.2 ∈ ({i,j,t} : Set _)) =
        ({i,j,t} : Finset _).offDiag := by
      ext p
      simp [P, and_assoc,and_left_comm,and_comm]
    calc
      _ = ∑ _p ∈ ({i,j,t} : Finset _).offDiag, (1 : ℕ) := by
        rw [← E, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split <;> simp_all only [ite_true, ite_false, not_false_eq_true]
      _ = 6 := by simp [a,b,c]
  have right (p) (h : p ∈ P) : ∑ T ∈ L, f T p = 1 := by
    obtain ⟨T,⟨ht,hi,hj⟩,hu⟩ := throughPair p.1 p.2 (Finset.mem_offDiag.mp h).2.2
    rw [Finset.sum_eq_single_of_mem T (by simpa [L] using ht)]
    · simp [f,hi,hj]
    · intro U hU hne
      exact if_neg (fun e => hne (hu U ⟨by simpa [L] using hU,e⟩))
  have H := Finset.sum_comm (s := L) (t := P) (f := f)
  rw [Finset.sum_congr rfl left, Finset.sum_congr rfl right] at H
  rw [Set.ncard_eq_toFinset_card']
  simpa [L,P,countCoord] using H

lemma identity_three : (lines (standard 3)).ncard = 7 := by
  have h := countLines 3
  norm_num at h
  omega

lemma identity_four : (lines (standard 4)).ncard = 35 := by
  have h := countLines 4
  norm_num at h
  omega

theorem main_theorem : ∀ k : ℕ, 4 ≤ k → Fintype.card (Coord k) = 2 ^ k - 1 ∧ ∃ S S' : Code k, IsSimplex S ∧ IsSimplex S' ∧ S ⊓ S' = ⊥ ∧ Disjoint (lines S) (lines S') := by
  intro k hk
  refine ⟨countCoord k, codes ?_⟩
  exact allGood k hk

end
end P026
