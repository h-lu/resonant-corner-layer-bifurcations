module
public import Resonant.SurfacePDE.Regularity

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

structure Matches (s : DataSet B a V 1) (v : Normal) (W : Coeff N) (h : ℝ) : Prop where
  scale : a = h^2
  first : ∀ y ∈ B.D, V y = h * beta v B.d W y - alpha v B.d y

namespace DataSet
variable {s : DataSet B a V 1}

lemma plain (s : DataSet B a V 1) (ξ ζ : B.space) :
    ⟪s.K ξ,s.K ζ⟫ = surfacePair B.D (B.J ξ) (B.J ζ) := by
  rw [s.mass (ξ := ξ) (ζ := ζ) EventuallyEq.rfl EventuallyEq.rfl,one_mul]

lemma norm (s : DataSet B a V 1) (ξ : B.space) : ‖s.K ξ‖^2 = ‖B.J ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,s.plain]
  exact (pair (B := B) (u := B.J ξ) (v := B.J ξ) EventuallyEq.rfl EventuallyEq.rfl).symm

lemma classical_pair (s : DataSet B a V 1) (hξ : B.Reads ξ f) (hζ : B.Reads ζ g) :
    ⟪s.K ξ,s.K ζ⟫ = surfacePair B.D f g := by
  rw [s.mass (ξ := ξ) (ζ := ζ) hξ.2.1 hζ.2.1,one_mul]

lemma mode (hm : Matches s v W h) (hξ : B.Reads ξ f) :
    SurfaceMode v B.d B.D W h l f ↔
      Smooth B.D f ∧ ⟪s.K ξ,s.K ξ⟫ = 1 ∧ s.Eigen l ξ := by
  rw [SurfaceMode,s.classical_pair hξ hξ,s.point hξ]
  simp only [Surface.effective_eq,op,hm.scale,Pi.one_apply,mul_one]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun y => forall_congr' fun hy => by rw [hm.first y hy]

end DataSet

namespace Expansion
variable {s : DataSet B a V 1} (A : Expansion s)

lemma modes (hm : Matches s v W h) :
    ∃ e : ℕ → Field N, (∀ i, B.Reads (A.vec i) (e i) ∧
      SurfaceMode v B.d B.D W h (A.val i) (e i)) ∧
      ∀ i j, i ≠ j → surfacePair B.D (e i) (e j) = 0 := by
  choose e he hsm using fun i => SurfacePDE.regularity (A.eig i)
  refine ⟨e,fun i => ⟨he i,(DataSet.mode hm (he i)).mpr ⟨hsm i,?_,A.eig i⟩⟩,?_⟩
  · rw [real_inner_self_eq_norm_sq,A.ortho.1 i,one_pow]
  intro i j hij
  rw [← s.classical_pair (he i) (he j)]
  exact A.ortho.2 hij
end Expansion

end Corner.SurfaceSpec
