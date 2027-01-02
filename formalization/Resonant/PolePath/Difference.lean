module
public import Resonant.PoleCount.Reduction

@[expose] public noncomputable section
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}

lemma increase (hf : LocallyLipschitzOn (Icc a b) f)
    (hs : ∀ᵐ x ∂volume.restrict (Icc a b), c ≤ deriv f x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : x ≤ y) :
    (y-x)*c ≤ f y - f x := by
  have ht : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨D,hd⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc (hf.mono ht)
  have hac := LipschitzOnWith.absolutelyContinuousOnInterval (K := D) (f := f) (a := x)
    (b := y) (by rwa [uIcc_of_le he])
  exact ac_bound hac he (ae_restrict_of_ae_restrict_of_subset ht hs)

lemma change (hf : LocallyLipschitzOn (Icc a b) f)
    (hs : ∀ᵐ x ∂volume.restrict (Icc a b), DifferentiableAt ℝ f x ∧ |deriv f x| ≤ c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ |y-x| *c := by
  have h₁ : ∀ᵐ x ∂volume.restrict (Icc a b), -c ≤ deriv f x :=
    hs.mono fun _ hi => (abs_le.mp hi.2).1
  have h₂ : ∀ᵐ x ∂volume.restrict (Icc a b), -c ≤ deriv (-f) x := by
    filter_upwards [hs] with x hi
    rw [hi.1.hasDerivAt.neg.deriv]
    exact neg_le_neg (abs_le.mp hi.2).2
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    have hh := increase hf.neg h₂ hx hy h
    simp only [Pi.neg_apply] at hh
    constructor <;> linarith only [hh,increase hf h₁ hx hy h]
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
  have hh := increase hf.neg h₂ hy hx h
  simp only [Pi.neg_apply] at hh
  constructor <;> linarith only [hh,increase hf h₁ hy hx h]

lemma graph (ha : 0 < a) (hv : 0 < v.a) (hC : 0 < C)
    (hg : ShapeGraph.Graph v.a (Icc a b) ε C 1 n m (ShapeGraph.mean U n m) f)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |inverse f y - inverse f x - (y^2-x^2)*(n:ℝ)^2/v.a| ≤ |y-x| *(2*C/a) := by
  have hf := InverseSquare.inverse_lip hg.1 (fun z hz => (hg.2.1 z hz).1.1)
  let g : Line := fun x => x^2*(n:ℝ)^2/v.a
  have hu : LocallyLipschitzOn (Icc a b) g :=
    ContDiffOn.locallyLipschitzOn (convex_Icc ..)
      (show ContDiff ℝ 1 g by unfold g; fun_prop).contDiffOn
  have hs : ∀ᵐ z ∂volume.restrict (Icc a b), DifferentiableAt ℝ (inverse f - g) z ∧
      |deriv (inverse f - g) z| ≤ 2*C/a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hg.2.2] with z hz he
    obtain ⟨hd,hr⟩ := InverseSquare.inverse_speed hv (ha.trans_le hz.1)
      (hg.2.1 z hz).1.1 he.1 he.2
    have hd' : HasDerivAt g (2*z*(n:ℝ)^2/v.a) z := by
      convert ((((hasDerivAt_id' z).pow 2).mul_const ((n:ℝ)^2)).div_const v.a) using 1
      norm_num
    refine ⟨(hd.hasDerivAt.sub hd').differentiableAt,?_⟩
    rw [(hd.hasDerivAt.sub hd').deriv]
    exact hr.trans (div_le_div_of_nonneg_left (by positivity) ha hz.1)
  have he := change (hf.sub hu) hs hx hy
  simp only [g] at he
  rw [show inverse f y - inverse f x - (y^2-x^2)*(n:ℝ)^2/v.a =
    inverse f y-y^2*(n:ℝ)^2/v.a - (inverse f x-x^2*(n:ℝ)^2/v.a) by ring]
  exact he

lemma identity (H₀ : Double G K x R N D s σ Y T) :
    ∃ C > 0, ∀ᶠ i in R.l,
      |(T i^2)⁻¹ - (R.h i^2)⁻¹ - (Y i^2-x^2)*(N i:ℝ)^2/v.a| ≤ |Y i-x| * C := by
  obtain ⟨ε,C,j,H,h⟩ := H₀.graph
  obtain ⟨_,a,b,_,rfl⟩ := H.interval
  have ha : 0 < a := by
    have ht := G.torus (interior_subset (H.inside (left_mem_Icc.mpr (H₀.mem.1.trans H₀.mem.2))))
    rw [← ht.2.2.1]
    exact ht.1.1
  have hc := H.bound
  refine ⟨2*C/a,by positivity,?_⟩
  filter_upwards [h,H₀.track.large.pos] with i hi hn
  obtain ⟨hj,hx,hy⟩ := hi
  obtain ⟨f,hf⟩ := H.roots _ _ hj (by exact_mod_cast hn)
  have he := graph ha G.cal.a_pos hc hf hx.mem hy.mem
  rw [inverse,(hf.2.1 _ hy.mem).2.2.2 _ hy.small hy.center.2.2 |>.symm,
    inverse,(hf.2.1 _ hx.mem).2.2.2 _ hx.small hx.center.2.2 |>.symm] at he
  exact he

end Corner.PolePath
