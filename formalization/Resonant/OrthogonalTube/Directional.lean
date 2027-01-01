module
public import Resonant.OrthogonalTube.Frame

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n m : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


def R : Slot := (1,0,0)
def T : Slot := (0,1,0)
def P : Slot := (0,0,1)

def D (d : Slot) (F : Slot → Y) (p : Slot) := fderiv ℝ F p d

lemma D_smooth (h : ContDiffAt ℝ ∞ F p) (d : Slot) :
    ContDiffAt ℝ ∞ (D d F) p :=
  (h.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const

lemma D_near (h : ContDiffAt ℝ ∞ F p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
  ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

lemma D_second (h : ContDiffAt ℝ ∞ F p) (d e : Slot) :
    D d (D e F) p = fderiv ℝ (fderiv ℝ F) p d e := by
  have hd := (h.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
  unfold D
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const e p)).fderiv]
  simp

lemma D_swap (h : ContDiffAt ℝ ∞ F p) (d e : Slot) :
    D d (D e F) p = D e (D d F) p := by
  rw [D_second h,D_second h]
  exact (h.isSymmSndFDerivAt (by simp)).eq d e

lemma D_congr {G : Slot → Y} (h : F =ᶠ[𝓝 p] G) (d) : D d F p = D d G p :=
  congrArg (fun L : Slot →L[ℝ] Y => L d) h.fderiv_eq

lemma D_mul (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) (d) :
    D d (fun q => A q * B q) p = D d A p * B p + A p * D d B p := by
  unfold D
  rw [show (fun q => A q * B q) = A * B from rfl, (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv]
  simp
  ring

lemma D_inner {Z : Slot → E N} (hx : DifferentiableAt ℝ X p)
    (hz : DifferentiableAt ℝ Z p) (d) :
    D d (fun q => ⟪X q,Z q⟫) p = ⟪D d X p,Z p⟫ + ⟪X p,D d Z p⟫ := by
  unfold D
  rw [(hx.hasFDerivAt.inner ℝ hz.hasFDerivAt).fderiv]
  simp [fderivInnerCLM,add_comm]

lemma D_const (d p : Slot) (c : Y) : D d (fun _ => c) p = 0 := by simp [D]

lemma cross (hx : ContDiffAt ℝ ∞ X p)
    (he : ∀ᶠ q in 𝓝 p, ⟪D d X q,D e X q⟫ = 0) :
    ⟪D d (D d X) p,D e X p⟫ =
      -D e (fun q => ⟪D d X q,D d X q⟫) p / 2 := by
  have hd := (D_smooth hx d).differentiableAt (by simp)
  have ht := (D_smooth hx e).differentiableAt (by simp)
  have he' := D_congr (F := fun q => ⟪D d X q,D e X q⟫) (G := fun _ => 0) he d
  rw [D_inner hd ht,D_const,D_swap hx d e] at he'
  rw [D_inner hd hd, real_inner_comm (D d X p) (D e (D d X) p)]
  linarith

lemma along (hx : ContDiffAt ℝ ∞ X p) (d) :
    ⟪D d (D d X) p,D d X p⟫ =
      D d (fun q => ⟪D d X q,D d X q⟫) p / 2 := by
  have hd := (D_smooth hx d).differentiableAt (by simp)
  rw [D_inner hd hd,real_inner_comm (D d X p) (D d (D d X) p)]
  ring


end Corner.OrthogonalTube
