module
public import Resonant.PolePath.Rectangle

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
variable (H₀ : Double G K x R N D s σ Y T)

include H₀

lemma freq_pos : 0 < Real.sqrt (v.a*s) := by
  apply Real.sqrt_pos.mpr
  exact mul_pos G.cal.a_pos (by rcases H₀.pole with rfl|rfl <;> norm_num)

lemma level (h : Within R x Y T X₁ X₂) :
    Tendsto (fun i => ShapeGraph.mainTerm v.a (N i) (D i) (X₁ i) (X₂ i)) R.l (𝓝 0) := by
  have ht := (scale H₀ h).pow 2
  rw [one_pow] at ht
  have hu := ((frequency H₀ h).pow 2).add (ht.mul (vertical H₀))
  rw [Real.sq_sqrt (mul_nonneg G.cal.a_pos.le H₀.track.interval.1),
      show v.a*s + 1*(v.a*(1-s)) = v.a by ring] at hu
  have hv := hu.sub_const v.a
  rw [sub_self] at hv
  refine hv.congr' ?_
  filter_upwards [R.pos] with i hi
  unfold ShapeGraph.mainTerm
  rw [← mul_pow (X₂ i / R.h i),← mul_assoc,div_mul_cancel₀ _ hi.ne']

lemma high (h : Within R x Y T X₁ X₂) :
    ∀ᶠ i in R.l, High (X₂ i) (N i) := by
  have ht := time H₀ h
  let R' : Regime ι := ⟨R.l,X₂,ht⟩
  have hz := R'.rpow (show 0 < 1 + (-1/3:ℝ) by norm_num)
  have he := (frequency H₀ h).div (shape H₀ h) (xpos H₀).ne'
  filter_upwards [hz.eventually_lt he (div_pos (freq_pos H₀) (xpos H₀)),R'.pos,
    (shape H₀ h).eventually (lt_mem_nhds (xpos H₀))] with i hi hj hk
  change 0 < X₂ i at hj
  change 0 < X₁ i at hk
  change X₂ i ^ (1+(-1/3:ℝ)) < X₂ i * X₁ i * N i / X₁ i at hi
  rw [Real.rpow_add hj,Real.rpow_one,mul_right_comm (X₂ i) (X₁ i),mul_div_cancel_right₀ _
    hk.ne'] at hi
  exact (lt_of_mul_lt_mul_left hi hj.le).le

lemma window (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ z ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      z ∈ K ∧ 0 < h ∧ NearEnergy v (G.Y z) (G.levels z) c h (N i) (D i) ∧
        High h (N i) ∧ h / meridianK (G.Y z) h (N i) ≤ 1 := by
  apply every
  intro X₁ X₂ h
  have ht := time H₀ h
  have hl := (level H₀ h).abs
  rw [abs_zero] at hl
  filter_upwards [stage H₀,high H₀ h,hl.eventually (Iic_mem_nhds hc),
    ht.eventually eventually_mem_nhdsWithin,
    (ht.mono_right nhdsWithin_le_nhds).eventually_lt (frequency H₀ h) (freq_pos H₀)]
    with i hi hn he hh hp
  have hz := hi (h i).1
  have hk := interior_subset (inside H₀ hz)
  have hG := G.torus hk
  refine ⟨hz,hh,⟨.inl hG.2.1,.inl ?_⟩,hn,?_⟩
  · rw [ShapeGraph.comparison (G.beta hk) hG.2.2.1]
    exact he
  rw [meridianK,hG.2.2.1]
  exact (div_le_one (lt_trans hh hp)).mpr hp.le

end Corner.PolePath
