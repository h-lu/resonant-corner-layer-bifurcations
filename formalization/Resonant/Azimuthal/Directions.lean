module
public import Resonant.Azimuthal.Parts

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}

def jet (I : Strip.Axis) (F : CylinderOp.Space) : CylinderOp.Space :=
  fun p => Words.part I (slice F p.2.2) p.1 p.2.1

def azD (F : CylinderOp.Space) : CylinderOp.Space :=
  fun p => deriv (fun t => F (p.1,p.2.1,t)) p.2.2

lemma smooth_D (hf : ContDiff ℝ ∞ F) (e : Slot) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ F p e) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma direction (hf : ContDiff ℝ ∞ F) (e : Slot) (he : ∀ p, G p = fderiv ℝ F p e) :
    ContDiff ℝ ∞ G := (funext he).symm ▸ smooth_D hf e

lemma jet_smooth (hf : ContDiff ℝ ∞ F) (I : Strip.Axis) :
    ContDiff ℝ ∞ (jet I F) := by
  fin_cases I
  · exact hf
  · refine direction hf (1,0) fun p => ?_
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  · refine direction hf (0,1,0) fun p => ?_
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2.1
      ((hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id' p.2.1).prodMk
        (hasDerivAt_const p.2.1 p.2.2)))).deriv

lemma az_smooth (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (azD F) := by
  refine direction hf (0,0,1) fun p => ?_
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk
      (hasDerivAt_id' p.2.2)))).deriv

lemma jet_read (hf : ContDiff ℝ ∞ F) (I : Strip.Axis) (m : ℤ) :
    read (jet I F) m = Words.part I (read F m) := by
  fin_cases I
  · rfl
  · exact funext fun z => funext fun x => (read_z hf m z x).symm
  · exact funext fun z => funext fun x => (read_x hf m z x).symm

lemma line (hf : ContDiff ℝ ∞ F) (z x : ℝ) : ContDiff ℝ ∞ (fun t => F (z,x,t)) :=
  hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

lemma read_angle (hf : ContDiff ℝ ∞ F)
    (hp : ∀ z x, Function.Periodic (fun t => F (z,x,t)) period) (m : ℤ) :
    read (angle F) m = -((m:ℂ)^2) • read F m :=
  funext fun z => funext fun x => twice (line hf z x) (hp z x) m

end Corner.Azimuthal
