module
public import Resonant.SurfaceSpec.Point
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import Resonant.Flatten.Metric

@[expose] public noncomputable section
namespace Corner.SurfacePDE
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
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}

lemma det_smooth (N : ℕ) : ContDiff ℝ ∞ (fun L : Endo N => L.det) := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  change ContDiff ℝ ∞ (fun L : Endo N => LinearMap.det (L : E N →ₗ[ℝ] E N))
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  rw [show (fun L : Endo N => LinearMap.toMatrix b b (L : E N →ₗ[ℝ] E N) (σ i) i) =
      fun L => (b.coord (σ i)).toContinuousLinearMap (L (b i)) from
    funext fun L => by rw [LinearMap.toMatrix_apply]; rfl]
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply (contDiff_const (c := b i)))

lemma metric_smooth (N : ℕ) : ContDiff ℝ ∞ (@metric N) := by
  have ha : ContDiff ℝ ∞ (fun L : Endo N => L.adjoint) :=
    (ContinuousLinearMap.adjoint : Endo N ≃ₗᵢ[ℝ] Endo N).contDiff
  rw [← contDiffOn_univ]
  exact (contDiffOn_const (c := euclid N)).clm_bilinearComp ha.contDiffOn ha.contDiffOn


lemma jac_reg (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : E N × ℝ => jac d p.1 p.2) (y,t) := by
  have hn := (Zoom.normal_inf hd hy).fderiv_right (m := ∞) (by simp)
  have hr : ContDiffAt ℝ ∞ (fun p : E N × ℝ => ContinuousLinearMap.id ℝ (E N) +
      p.2 • fderiv ℝ d.normal p.1) (y,t) :=
    contDiffAt_const.add (contDiffAt_snd.smul (hn.comp (f := Prod.fst) _ contDiffAt_fst))
  exact (det_smooth N).contDiffAt.comp _ hr


def proj (d : Data N) (y : E N) : Endo N :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (d.normal y)).smulRight (d.normal y)

def shift (d : Data N) (y : E N) (t : ℝ) : Endo N :=
  ContinuousLinearMap.id ℝ _ + t • (fderiv ℝ d.normal y).comp (proj d y)

def tensor (T : Collar d) (x : E N) : Form N :=
  (jac d (T.π x) (T.ρ x))⁻¹ • metric (shift d (T.π x) (T.ρ x))

def matrix (T : Collar d) (x : E N) := asMatrix (tensor T x)
def mass (T : Collar d) (q : Field N) (x : E N) :=
  (jac d (T.π x) (T.ρ x))⁻¹ * q (T.π x)

lemma shift_apply (d : Data N) (y e : E N) (t : ℝ) :
    shift d y t e = e + t • fderiv ℝ d.normal y (Corner.project d y e) := rfl

lemma shift_smooth (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun z : E N × ℝ => shift d z.1 z.2) (y,t) := by
  have hn := Zoom.normal_inf hd hy
  have hp : ContDiffAt ℝ ∞ (proj d) y := contDiffAt_const.sub
    (((innerSL ℝ).contDiff.contDiffAt.comp y hn).smulRight hn)
  have hl : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ d.normal z).comp (proj d z)) y :=
    (hn.fderiv_right (m := ∞) (by simp)).clm_comp hp
  have he := hl.comp (f := Prod.fst) (y,t) contDiffAt_fst
  have ht := (show ContDiffAt ℝ ∞ Prod.snd (y,t) from contDiffAt_snd).smul he
  exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ (E N))).add ht

lemma at_zero (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) :
    tensor T y = euclid N := by
  obtain ⟨hρ,hπ⟩ := T.inverse y hy 0 (by simpa using hd.tube.1.trans T.radius)
  simp [Data.atR] at hρ hπ
  have he : shift d y 0 = ContinuousLinearMap.id ℝ _ := by
    ext e
    rw [shift_apply,zero_smul,add_zero]; rfl
  ext v w
  simp only [tensor,hρ,hπ,Tube.jac_zero,inv_one,one_smul,he,
    metric,ContinuousLinearMap.adjoint_id]
  rfl

end Corner.SurfacePDE
