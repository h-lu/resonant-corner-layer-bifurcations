module
public import Resonant.LevelDrift.Integration

@[expose] public noncomputable section
namespace Corner.LevelDrift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}

def segment (R : Regime ι) (τ : ι → ℝ) (i : ι) := uIcc (R.h i) (timeH (R.h i) (τ i))
def path (R : Regime ι) (τ : ι → ℝ) := RankOne.across R (segment R τ)

lemma first (R : Regime ι) (τ : ι → ℝ) : Tendsto Prod.fst (path R τ).l R.l :=
  RankOne.range_fst _ _

lemma at_path (R : Regime ι) (τ : ι → ℝ) :
    ∀ᶠ z in (path R τ).l, z.2 ∈ segment R τ z.1 :=
  RankOne.over_iff.mpr (Eventually.of_forall fun _ _ h => h)

lemma ratio (ht : Tendsto τ₁ R.l (𝓝 0)) :
    Tendsto (fun z => z.2 / timeH (R.h z.1) (τ₁ z.1)) (path R τ₁).l (𝓝 1) := by
  let f := fun z : ι × ℝ => Real.exp (-(τ₁ z.1))
  have hf : Tendsto f (path R τ₁).l (𝓝 1) := by
    simpa only [neg_zero,Real.exp_zero] using! (ht.neg.rexp.comp (first R τ₁))
  have he : ∀ᶠ z in (path R τ₁).l, z.2 / timeH (R.h z.1) (τ₁ z.1) ∈ uIcc (f z) 1 := by
    filter_upwards [at_path R τ₁,(first R τ₁).eventually R.pos] with z hz hp
    have h₀ : 0 < timeH (R.h z.1) (τ₁ z.1) := mul_pos hp (Real.exp_pos _)
    have hi : R.h z.1 / timeH (R.h z.1) (τ₁ z.1) = f z := by
      rw [timeH,show f z = _ from Real.exp_neg _,← one_div]
      field_simp
    rw [← hi]
    have hh := Set.mem_image_of_mem (fun t => t / timeH (R.h z.1) (τ₁ z.1)) hz
    rwa [segment,Set.image_div_const_uIcc,div_self h₀.ne'] at hh
  have hl := hf.min (tendsto_const_nhds (x := (1:ℝ)))
  have hu := hf.max (tendsto_const_nhds (x := (1:ℝ)))
  rw [min_self] at hl
  rw [max_self] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

lemma coordinate (ht : Tendsto τ₁ R.l (𝓝 0)) :
    Tendsto Prod.snd (path R τ₁).l (𝓝 (0:ℝ)) := by
  have he := (ratio ht).mul ((Isolate.move ht).zero.comp (first R τ₁))
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [(first R τ₁).eventually (Isolate.move ht).pos] with z hz
  exact div_mul_cancel₀ _ hz.ne'

end Corner.LevelDrift
