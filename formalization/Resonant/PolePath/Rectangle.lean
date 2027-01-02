module
public import Resonant.PolePath.Scale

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

def Within (R : Regime ι) (x : ℝ) (Y T X₁ X₂ : ι → ℝ) :=
  ∀ i, X₁ i ∈ uIcc x (Y i) ∧ X₂ i ∈ uIcc (R.h i) (T i)

lemma every {p : ι → ℝ → ℝ → Prop}
    (hp : ∀ X₁ X₂, Within R x Y T X₁ X₂ → ∀ᶠ i in R.l, p i (X₁ i) (X₂ i)) :
    ∀ᶠ i in R.l, ∀ z ∈ uIcc x (Y i), ∀ t ∈ uIcc (R.h i) (T i), p i z t := by
  have he (i : ι) : ∃ z ∈ uIcc x (Y i), ∃ t ∈ uIcc (R.h i) (T i),
      p i z t → ∀ y ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i), p i y h := by
    by_cases hh : ∀ y ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i), p i y h
    · exact ⟨x,left_mem_uIcc,_,left_mem_uIcc,fun _ => hh⟩
    push Not at hh
    obtain ⟨y,hy,h,hh,hp⟩ := hh
    exact ⟨y,hy,h,hh,fun ht => False.elim (hp ht)⟩
  choose X₁ h₁ X₂ h₂ h₃ using he
  exact (hp X₁ X₂ (fun i => ⟨h₁ i,h₂ i⟩)).mono h₃

lemma between (h₁ : Tendsto X₁ R.l (𝓝 a)) (h₂ : Tendsto X₂ R.l (𝓝 a))
    (h : ∀ᶠ i in R.l, X i ∈ uIcc (X₁ i) (X₂ i)) :
    Tendsto X R.l (𝓝 a) := by
  have hl := h₁.min h₂
  have hu := h₁.max h₂
  rw [min_self] at hl
  rw [max_self] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

include H₀

lemma shape (h : Within R x Y T X₁ X₂) : Tendsto X₁ R.l (𝓝 x) :=
  between tendsto_const_nhds (near H₀) (Eventually.of_forall fun i => (h i).1)

lemma scale (h : Within R x Y T X₁ X₂) : Tendsto (fun i => X₂ i/R.h i) R.l (𝓝 1) := by
  refine between tendsto_const_nhds (ratio_limit H₀) ?_
  filter_upwards [R.pos] with i hi
  have he := (h i).2
  rw [mem_uIcc] at he ⊢
  rcases he with he|he
  · exact .inl ⟨(one_le_div hi).mpr he.1,div_le_div_of_nonneg_right he.2 hi.le⟩
  exact .inr ⟨div_le_div_of_nonneg_right he.1 hi.le,(div_le_one hi).mpr he.2⟩

lemma time (h : Within R x Y T X₁ X₂) : Tendsto X₂ R.l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨between R.zero
    ((time_zero H₀).mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall fun i => (h i).2),?_⟩
  filter_upwards [R.pos,inside_height H₀] with i hi hh
  exact (half_pos hi).trans_le (hh _ (h i).2).1

lemma frequency (h : Within R x Y T X₁ X₂) :
    Tendsto (fun i => X₂ i*X₁ i*N i) R.l (𝓝 (Real.sqrt (v.a*s))) := by
  have hx := xpos H₀
  have ht := (((scale H₀ h).mul ((shape H₀ h).div_const x)).mul (horizontal H₀).sqrt)
  rw [div_self hx.ne',one_mul,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos] with i hi
  rw [Real.sqrt_sq (by positivity)]
  field_simp

end Corner.PolePath
