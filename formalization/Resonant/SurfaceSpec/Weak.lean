module
public import Resonant.SurfaceSpec.Mass

@[expose] public noncomputable section
namespace Corner.SurfaceSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}

namespace DataSet
variable (s : DataSet B a V ρ)
include s

def Q : B.space →L[ℝ] B.space →L[ℝ] ℝ :=
  formAdd a 1 (dotPair.bilinearComp B.G B.G)
    (dotPair.bilinearComp ((times B s.hV).comp B.J) B.J)

def shifted (c : ℝ) : B.space →L[ℝ] B.space →L[ℝ] ℝ :=
  s.Q + c • dotPair.bilinearComp s.K s.K

def Eigen (l : ℝ) (ξ : B.space) :=
  ∀ ζ, s.Q ξ ζ = l * ⟪s.K ξ,s.K ζ⟫

lemma apply (ξ ζ : B.space) : s.Q ξ ζ = a * ⟪B.G ξ,B.G ζ⟫ +
    ⟪times B s.hV (B.J ξ),B.J ζ⟫ := by
  conv_rhs => rhs; rw [← one_mul ⟪_,_⟫]
  rfl

lemma plus (c : ℝ) (ξ ζ : B.space) :
    s.shifted c ξ ζ = s.Q ξ ζ + c * ⟪s.K ξ,s.K ζ⟫ := rfl

lemma potential (hξ : ⇑(B.J ξ) =ᵐ[μ B] f) (hζ : ⇑(B.J ζ) =ᵐ[μ B] g) :
    ⟪times B s.hV (B.J ξ),B.J ζ⟫ = surfacePair B.D (V*f) g :=
  pair (B := B) (times_ae B s.hV hξ) hζ

lemma integral (hξ : B.Reads ξ f) (hζ : B.Reads ζ g) :
    s.Q ξ ζ = form B.d B.D a V f g := by
  rw [s.apply,pair_grad hξ hζ,s.potential hξ.2.1 hζ.2.1]
  rfl

lemma symm (ξ ζ : B.space) : s.Q ξ ζ = s.Q ζ ξ := by
  rw [s.apply,s.apply,real_inner_comm (B.G ξ),
    s.potential (ξ := ξ) (ζ := ζ) EventuallyEq.rfl EventuallyEq.rfl,
    s.potential (ξ := ζ) (ζ := ξ) EventuallyEq.rfl EventuallyEq.rfl]
  congr 1
  unfold surfacePair
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

lemma symm_plus (c : ℝ) (ξ ζ : B.space) : s.shifted c ξ ζ = s.shifted c ζ ξ := by
  rw [s.plus,s.plus,s.symm ξ,real_inner_comm (s.K ξ)]

lemma eigen_iff (c : ℝ) : s.Eigen l ξ ↔
    ∀ ζ, s.shifted c ξ ζ = (l+c) * ⟪s.K ξ,s.K ζ⟫ := by
  simp only [Eigen,s.plus,add_mul,add_left_inj]

lemma shift_exists : ∃ c, ∀ x ∈ B.D, 1 ≤ V x + c * ρ x := by
  obtain ⟨c,hc⟩ := B.compact.exists_bound_of_continuousOn
    ((continuousOn_const (c := 1) |>.sub s.hV).div s.hw (fun x hx => (s.weight x hx).ne'))
  refine ⟨c,fun x hx => ?_⟩
  rw [← sub_le_iff_le_add',← div_le_iff₀ (s.weight x hx)]
  exact (le_abs_self _).trans (hc x hx)

lemma lower (hc : ∀ x ∈ B.D, 1 ≤ V x + c * ρ x) (ξ : B.space) :
    ‖B.J ξ‖^2 ≤ ⟪times B s.hV (B.J ξ),B.J ξ⟫ + c * ⟪s.K ξ,s.K ξ⟫ := by
  let f : Field N := B.J ξ
  have hf : MemLp f 2 (μ B) := Lp.memLp _
  have hv : Integrable (fun x => (V*f) x * f x) (μ B) :=
    (show MemLp (V*f) 2 (μ B) from (bounded B s.hV).mul hf).integrable_mul hf
  have hw : Integrable (fun x => (ρ*f) x * f x) (μ B) :=
    (show MemLp (ρ*f) 2 (μ B) from (bounded B s.hw).mul hf).integrable_mul hf
  have hu : ⇑(B.J ξ) =ᵐ[μ B] f := EventuallyEq.rfl
  rw [← real_inner_self_eq_norm_sq,pair (B := B) hu hu,s.potential hu hu,s.mass hu hu]
  unfold surfacePair
  rw [← integral_const_mul,← integral_add hv (hw.const_mul c)]
  refine integral_mono_ae (hf.integrable_mul hf) (hv.add (hw.const_mul c)) ?_
  filter_upwards [ae_restrict_mem B.measurable] with x hx
  simp only [Pi.mul_apply]
  nlinarith only [mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg (f x))]

lemma coercive : ∃ c, IsCoercive (s.shifted c) := by
  obtain ⟨c,hc⟩ := s.shift_exists
  refine ⟨c,min 1 a,lt_min one_pos s.pos,fun ξ => ?_⟩
  rw [mul_assoc,← sq,B.norm_sq,s.plus,s.apply,real_inner_self_eq_norm_sq]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 a) (sq_nonneg ‖B.J ξ‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 a) (sq_nonneg ‖B.G ξ‖)
  linarith only [h₁,h₂,s.lower hc ξ]

end DataSet

end Corner.SurfaceSpec
