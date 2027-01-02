module
public import Resonant.ShapeSlide.Bound

@[expose] public noncomputable section
namespace Corner.ShapeSlide
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}

def Vanishes (I : Set ℝ) (U : Profile) := ∀ ρ ∈ I, ∀ x, U (ρ,x) 0 = 0

lemma size_of_estimate (hC : 0 < C) (hδ : 0 < δ) (n : ℕ)
    (he : ∀ ρ ∈ K, ∀ x r, |r| < δ → |U (ρ,x) r| ≤ C*|r|^n) :
    Size K n (slide U) := by
  refine ⟨n,C,hC,?_⟩
  filter_upwards [ShapeOrder.inside K,ShapeOrder.pos K,
    (ShapeOrder.shrink K).eventually (Metric.ball_mem_nhds (0:ℝ) hδ)] with y hy hh hr
  have hs : |y.1.2*y.2.1| < δ := by simpa [mem_ball,Real.dist_eq] using hr
  refine (he _ hy.1 y.2.2 _ hs).trans ?_
  rw [abs_mul,abs_of_pos hh,mul_pow,← mul_assoc,GroundForm.height]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (by positivity)

lemma linear (D : Domain I K) (hu : Radial I U) (hz : Vanishes I U) :
    Size K 1 (slide U) := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := control D hu
  apply size_of_estimate hC hδ
  intro ρ hr x r ht
  have he := increment (f := U (ρ,x)) (r := r) (C := C)
    fun t h => hb _ hr _ _ (h.trans_lt ht)
  rwa [hz ρ (D.inside hr),sub_zero,← pow_one |r|] at he

lemma quadratic (D : Domain I K) (hu : Radial I U) (hz : Vanishes I U)
    (he : ∀ p, Function.Even (U p)) : Size K 2 (slide U) := by
  obtain ⟨_,_,δ,hδ,hb⟩ := control D hu
  obtain ⟨C,hC,ε,hε,ha⟩ := control D (up_radial hu)
  apply size_of_estimate hC (lt_min hδ hε)
  intro ρ hr x r ht
  have h₀ : deriv (U (ρ,x)) 0 = 0 := by
    have hh := congrArg (fun f => deriv f 0)
      (show (fun t => U (ρ,x) (-t)) = U (ρ,x) from funext (he _))
    simp only [deriv_comp_neg,neg_zero] at hh
    linarith
  have hm (t : ℝ) (ht' : |t| ≤ |r|) :
      DifferentiableAt ℝ (U (ρ,x)) t ∧ |deriv (U (ρ,x)) t| ≤ C * |r| := by
    have h₁ := increment (f := up U (ρ,x)) (r := t) (C := C)
      fun u h => ha _ hr _ _ (h.trans_lt (ht'.trans_lt (lt_min_iff.mp ht).2))
    rw [up,h₀,sub_zero] at h₁
    exact ⟨(hb _ hr x _ (ht'.trans_lt (lt_min_iff.mp ht).1)).1,
      h₁.trans (mul_le_mul_of_nonneg_left ht' hC.le)⟩
  have hh := increment hm
  rwa [hz ρ (D.inside hr),sub_zero,mul_assoc,← sq] at hh

end Corner.ShapeSlide
