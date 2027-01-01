module
public import Resonant.ShapeOrder.Domain

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

def Check (K : Set ℝ) (n k : ℕ) (C : ℝ) (F : Family) :=
  ∀ᶠ y in tests K, |F y.1 y.2| ≤ C * y.1.2^n * height k y.2.1

def Size (K : Set ℝ) (n : ℕ) (F : Family) :=
  ∃ k : ℕ, ∃ C > 0, Check K n k C F

lemma mono_height (h : k ≤ m) (x : ℝ) : height k x ≤ height m x :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) h

lemma Check.weaken (H : Check K n k C F) (hk : k ≤ m) (hp : 0 ≤ C) (hC : C ≤ D) :
    Check K n m D F := by
  filter_upwards [H,pos K] with y hy ht
  exact hy.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC (pow_nonneg ht.le _))
    (mono_height hk _) (height_pos ..).le (mul_nonneg (hp.trans hC) (pow_nonneg ht.le _)))

namespace Size

lemma common (hf : Size K n F) : ∀ᶠ k : ℕ in atTop, Check K n k k F := by
  obtain ⟨m,C,hC,h⟩ := hf
  filter_upwards [eventually_ge_atTop m, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C)] with k hk hc
  exact h.weaken hk hC.le hc

lemma congr (hf : Size K n F)
    (he : ∀ᶠ y in tests K, F y.1 y.2 = G y.1 y.2) : Size K n G := by
  obtain ⟨k,C,hC,h⟩ := hf
  refine ⟨k,C,hC,?_⟩
  filter_upwards [h,he] with y hy hr
  rw [← hr]
  exact hy

lemma lower (hf : Size K n F) (hm : m ≤ n) : Size K m F := by
  obtain ⟨k,C,hC,h⟩ := hf
  refine ⟨k,C,hC,?_⟩
  filter_upwards [h,(time K).eventually (Ioc_mem_nhdsGT one_pos)] with y hy ht
  exact hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 hm) hC.le) (height_pos ..).le)

lemma reverse (hf : Size K n F) : Size K n (ShapeOrder.reverse F) := by
  obtain ⟨k,C,hC,h⟩ := hf
  refine ⟨k,C,hC,?_⟩
  filter_upwards [(mirror K).eventually h] with y hy
  simpa only [ShapeOrder.reverse,flip,height,abs_neg] using hy

lemma neg (hf : Size K n F) : Size K n (-F) := by
  simpa only [Size,Check,Pi.neg_apply,abs_neg] using hf

lemma add (hf : Size K n F) (hg : Size K n G) : Size K n (F+G) := by
  obtain ⟨k,hk,hf,hg⟩ := ((eventually_gt_atTop 0).and (hf.common.and hg.common)).exists
  refine ⟨k,(k:ℝ)+k,by positivity,?_⟩
  filter_upwards [hf,hg] with y ha hb
  rw [Pi.add_apply,Pi.add_apply,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add ha hb)

lemma sub (hf : Size K n F) (hg : Size K n G) : Size K n (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Size K n F) (hg : Size K m G) : Size K (n+m) (F*G) := by
  obtain ⟨i,C,hC,ha⟩ := hf
  obtain ⟨j,D,hD,hb⟩ := hg
  refine ⟨i+j,C*D,mul_pos hC hD,?_⟩
  filter_upwards [ha,hb] with y h₁ h₂
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq ?_
  unfold height
  rw [pow_add,pow_add]
  ring

lemma constant (K : Set ℝ) (c : ℝ) : Size K 0 (const c) := by
  refine ⟨0,|c|+1,by positivity,Eventually.of_forall fun y => ?_⟩
  simp [const,height]

lemma zero (K : Set ℝ) (n : ℕ) : Size K n 0 := by
  refine ⟨0,1,one_pos,?_⟩
  filter_upwards [pos K] with y hy
  simp only [Pi.zero_apply,abs_zero,one_mul,height,pow_zero,mul_one]
  exact pow_nonneg hy.le _

end Size

end Corner.ShapeOrder
