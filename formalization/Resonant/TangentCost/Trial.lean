module
public import Resonant.TangentCost.Difference

@[expose] public noncomputable section
namespace Corner.TangentCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row tilt)
open SliceForm (val field_cont left_cont right_cont delta_bound reverse_bound)
variable (H : Row v T χ K h y)

def trial (v : Normal) (T : Collar d) (D : Set (E N)) (χ : Line) (h : ℝ) (p : Field N) :=
  Compression.lift T D (kernel v d χ h) p

lemma classical (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cut χ d.r₀) (hp : Surface.C2 D p) (h : ℝ) :
    ClassicalField d (trial v T D χ h p) := by
  have hr := lift_reg (k := kernel v d χ h) hd T hl hc
    (fun _ _ _ ht => by simp [kernel,shape,ht])
    (fun y hy t ht => ((shape_reg hv hd hc (hl.1 hy) h t).of_le (m := 2) (by simp)).div
      (joint_reg hd (hl.1 hy) ht) (half_pos hd (hl.1 hy) ht).ne') hp
  refine ⟨fun _ _ => hr.contDiffAt,?_⟩
  intro x hx e _
  rw [hd.isOpen.frontier_eq] at hx
  rw [trial,(near_zero (k := kernel v d χ h) (f := p) hd T hl hx.2).fderiv_eq]
  simp

lemma amplitude_c2 (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hu : ClassicalField d u) :
    Surface.C2 D (amplitude v d χ h u) := by
  intro y hy
  have ha := amount_pos hv hd hc hh (hl.1 hy)
  exact (compressed_reg hv hd hc (hl.1 hy) hh hu).div
    (((amount_reg hv hd hc (hl.1 hy) h).sqrt ha.ne').of_le (by simp))
    (Real.sqrt_pos.mpr ha).ne'

include H
lemma parts (hl : Label d D) (hy : y ∈ D) (hp : Surface.C2 D p) :
    Parts v d χ h y (h • tang d y p) (trial v T D χ h p) (p y) 0 := by
  intro r hr
  have hw := classical H.cal H.geom T hl H.cut hp h
  have hf := (SliceForm.along_trace H.geom H.base hw).diff hr
  have hk := (SliceForm.along_kernel H.cal H.geom H.base H.cut h).diff hr
  have hg := (hp y hy).differentiableAt (by decide)
  have he := SliceForm.tang_congr H.geom H.base hf (hk.mul hg) (by
    filter_upwards [Zoom.same_component H.geom H.base] with z hz hz'
    exact lift_at T hl ((Zoom.label_iff hl H.base (hz hz')).mpr hy) hr)
  rw [SliceForm.tang_mul d hk hg] at he
  rw [Pi.zero_apply,zero_add,field,flat]
  unfold trace at he
  rw [he,left,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,kernel]
  have hh := (half_pos H.geom H.base hr).ne'
  congr 2
  · field_simp
  · ring

lemma trial_upper (hl : Label d D) (hy : y ∈ D) (hp : Surface.C2 D p) :
    let e := h • tang d y p
    size d (actual d h y (trial v T D χ h p)) ≤ ‖e‖^2 + high d K*h^2*(‖e‖^2 + p y ^ 2) :=
  upper H (classical H.cal H.geom T hl H.cut hp h) (parts H hl hy hp)

end Corner.TangentCost
