module
public import Resonant.PacketTrace.Sample

@[expose] public noncomputable section
namespace Corner.PacketTrace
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
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real

def mode (A : SurfaceSpec.Expansion s) (i : ℕ) :=
  (SurfacePDE.regularity (A.eig i)).choose

lemma reads (A : SurfaceSpec.Expansion s) (i : ℕ) : B.Reads (A.vec i) (mode A i) :=
  (SurfacePDE.regularity (A.eig i)).choose_spec.1

lemma smooth (A : SurfaceSpec.Expansion s) (i : ℕ) : Smooth B.D (mode A i) :=
  (SurfacePDE.regularity (A.eig i)).choose_spec.2

lemma cont (A : SurfaceSpec.Expansion s) (i : ℕ) : ContinuousOn (mode A i) B.D :=
  (reads A i).1.cont

def normSq (B : Sheet N) (ρ f : Field N) := ∫ y in B.D, ρ y * (f y)^2 ∂area N

def coeff (A : SurfaceSpec.Expansion s) (i : ℕ) (f : Field N) :=
  ∫ y in B.D, ρ y * f y * mode A i y ∂area N

lemma norm_id (hξ : B.Reads ξ f) (s : DataSet B 1 0 ρ) :
    ⟪s.K ξ,s.K ξ⟫ = normSq B ρ f := by
  rw [s.mass hξ.2.1 hξ.2.1]
  simp [normSq,surfacePair,sq,mul_assoc]

lemma coeff_id (A : SurfaceSpec.Expansion s) (i : ℕ) (hξ : B.Reads ξ f) :
    ⟪A.basis i,s.K ξ⟫ = coeff A i f := by
  rw [← A.image,real_inner_comm,s.mass hξ.2.1 (reads A i).2.1]
  rfl

lemma parseval (A : SurfaceSpec.Expansion s) (hf : Smooth B.D f) :
    HasSum (fun i => (coeff A i f)^2) (normSq B ρ f) := by
  obtain ⟨ξ,hξ⟩ := B.read (Surface.c2 hf)
  have he (i) : ⟪s.K ξ,A.basis i⟫ * ⟪A.basis i,s.K ξ⟫ = (coeff A i f)^2 := by
    rw [real_inner_comm,coeff_id A i hξ,sq]
  simpa only [he,norm_id hξ] using A.basis.hasSum_inner_mul_inner (s.K ξ) (s.K ξ)

lemma bessel (A : SurfaceSpec.Expansion s) (hf : Smooth B.D f) (I : Finset ℕ) :
    ∑ i ∈ I, (coeff A i f)^2 ≤ normSq B ρ f := by
  have he := parseval A hf
  exact (he.summable.sum_le_tsum I (fun i _ => sq_nonneg (coeff A i f))).trans_eq he.tsum_eq

lemma unit (A : SurfaceSpec.Expansion s) (i : ℕ) : normSq B ρ (mode A i) = 1 := by
  rw [← norm_id (reads A i) s,real_inner_self_eq_norm_sq,A.ortho.1 i,one_pow]

lemma nonnegative (A : SurfaceSpec.Expansion s) (i : ℕ) : 0 ≤ A.val i := by
  have he := A.eig i (A.vec i)
  rw [real_inner_self_eq_norm_sq,A.ortho.1 i,one_pow,mul_one,s.apply,
    s.potential (ξ := A.vec i) (ζ := A.vec i) EventuallyEq.rfl EventuallyEq.rfl] at he
  rw [← he,real_inner_self_eq_norm_sq]
  simpa [surfacePair] using sq_nonneg ‖B.G (A.vec i)‖

end Corner.PacketTrace
