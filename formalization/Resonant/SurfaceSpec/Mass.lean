module
public import Resonant.SurfaceLift.Compact
public import Resonant.Physical.Expansion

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

abbrev μ (B : Sheet N) := (area N).restrict B.D

lemma bounded (B : Sheet N) (hf : ContinuousOn f B.D) : MemLp f ⊤ (μ B) := by
  have := B.finite
  obtain ⟨C,hC⟩ := B.compact.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable B.measurable) C
  filter_upwards [ae_restrict_mem B.measurable] with x hx
  exact hC x hx

def times (B : Sheet N) (hf : ContinuousOn f B.D) : B.L2 →L[ℝ] B.L2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (μ B) ⊤ 2 2 ((bounded B hf).toLp f)

lemma times_ae (B : Sheet N) (hf : ContinuousOn f B.D)
    {u : B.L2} (hu : ⇑u =ᵐ[μ B] g) :
    ⇑(times B hf u) =ᵐ[μ B] fun x => f x * g x := by
  rw [times,ContinuousLinearMap.holderL_apply_apply]
  refine EventuallyEq.trans ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _) ?_
  filter_upwards [(bounded B hf).coeFn_toLp,hu] with x hx hx'
  simp [hx,hx']

lemma pair {u v : B.L2} (hu : ⇑u =ᵐ[μ B] f) (hv : ⇑v =ᵐ[μ B] g) :
    ⟪u,v⟫ = surfacePair B.D f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with x hx hy
  simp [hx,hy,mul_comm]

lemma pair_grad (hξ : B.Reads ξ f) (hζ : B.Reads ζ g) :
    ⟪B.G ξ,B.G ζ⟫ = energy B.d B.D f g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [show ⇑(B.G ξ) =ᵐ[μ B] grad B.d f from hξ.2.2,
    show ⇑(B.G ζ) =ᵐ[μ B] grad B.d g from hζ.2.2] with x hx hy
  rw [hx,hy]

structure DataSet (B : Sheet N) (a : ℝ) (V ρ : Field N) : Prop where
  ne : B.D.Nonempty
  pos : 0 < a
  pot : Smooth B.D V
  reg : Smooth B.D ρ
  weight : ∀ y ∈ B.D, 0 < ρ y

namespace DataSet
variable (s : DataSet B a V ρ)
include s

lemma hV : ContinuousOn V B.D := (Surface.c2 s.pot).cont
lemma hw : ContinuousOn ρ B.D := (Surface.c2 s.reg).cont
lemma root : ContinuousOn (fun x => Real.sqrt (ρ x)) B.D := s.hw.sqrt

def M : B.L2 →L[ℝ] B.L2 := times B s.root
def K : B.space →L[ℝ] B.L2 := s.M.comp B.J

lemma onto : Function.Surjective s.M := by
  intro u
  have ht := s.root.inv₀ (fun x hx => (Real.sqrt_pos.mpr (s.weight x hx)).ne')
  refine ⟨times B ht u,Lp.ext ?_⟩
  refine (times_ae B s.root (times_ae B ht (u := u) EventuallyEq.rfl)).trans ?_
  filter_upwards [ae_restrict_mem B.measurable] with x hx
  have := (Real.sqrt_pos.mpr (s.weight x hx)).ne'
  dsimp
  field_simp

lemma dense : DenseRange s.K :=
  s.onto.denseRange.comp B.dense_J s.M.continuous
lemma compact : IsCompactOperator s.K := (SurfaceLift.compact B).clm_comp s.M

lemma mass (hξ : ⇑(B.J ξ) =ᵐ[μ B] f) (hζ : ⇑(B.J ζ) =ᵐ[μ B] g) :
    ⟪s.K ξ,s.K ζ⟫ = surfacePair B.D (ρ*f) g := by
  rw [show ⟪s.K ξ,s.K ζ⟫ = _ from pair (B := B) (times_ae B s.root hξ) (times_ae B s.root hζ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem B.measurable] with x hx
  simp only [Pi.mul_apply]
  linear_combination f x * g x * Real.sq_sqrt (s.weight x hx).le

end DataSet

end Corner.SurfaceSpec
