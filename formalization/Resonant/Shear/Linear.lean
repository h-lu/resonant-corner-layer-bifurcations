module
public import Resonant.Shear.Polynomial

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def Lin (u : Point → ℝ) (a : ℝ) (w : Point → ℝ) :=
  Poly w ∧ ∃ e, Poly e ∧ ∀ᶠ q in Band.limit, u q = a + q.h * (w q + q.h * e q)

lemma Lin.const (a : ℝ) : Lin (fun _ => a) a (fun _ => 0) :=
  ⟨Poly.const _,_,Poly.const 0,Eventually.of_forall fun _ => by simp⟩

lemma Lin.poly (hu : Lin u r w) : Poly u := by
  obtain ⟨hw,e,he,hu⟩ := hu
  obtain ⟨m,hm⟩ := (Poly.const r).add (Poly.time.mul (hw.add (Poly.time.mul he)))
  exact ⟨m,hm.congr' (hu.mono fun _ hx => hx.symm) (EventuallyEq.rfl)⟩

lemma Lin.congr {u' w' : Point → ℝ} (hu : Lin u r w) (he : u =ᶠ[Band.limit] u')
    (hr : r = s) (hw : ∀ q, w q = w' q) : Lin u' s w' := by
  subst s
  rw [← funext hw]
  obtain ⟨hw,e,hh,ha⟩ := hu
  exact ⟨hw,e,hh,he.symm.trans ha⟩

lemma Lin.add {u' w' : Point → ℝ} (hu : Lin u r w) (hv : Lin u' s w') :
    Lin (fun q => u q + u' q) (r+s) (fun q => w q + w' q) := by
  obtain ⟨hw,e,he,ha⟩ := hu
  obtain ⟨hw',d,hd,hb⟩ := hv
  refine ⟨hw.add hw',_,he.add hd,?_⟩
  filter_upwards [ha,hb] with q h₁ h₂
  rw [h₁,h₂]
  ring

lemma Lin.mul {u' w' : Point → ℝ} (hu : Lin u r w) (hv : Lin u' s w') :
    Lin (fun q => u q * u' q) (r*s) (fun q => w q * s + r * w' q) := by
  have hp := hv.poly
  obtain ⟨hw,e,he,ha⟩ := hu
  obtain ⟨hw',d,hd,hb⟩ := hv
  refine ⟨(hw.mul (Poly.const s)).add ((Poly.const r).mul hw'),_,
    ((he.mul hp).add (hw.mul (hw'.add (Poly.time.mul hd)))).add ((Poly.const r).mul hd),?_⟩
  filter_upwards [ha,hb] with q h₁ h₂
  rw [h₁,h₂]
  ring

lemma metric (hf : Band.Smooth F) (he : ∀ x, F (0,x) = r) :
    Lin (fun q => F (Band.loc q)) r (fun q => q.p.1 * slice F (0,q.p.2)) := by
  refine ⟨Poly.space.mul (Poly.core (core_reg (hf.partial _))),_,
    (Poly.space.pow 2).mul (Poly.shift (tail_reg (tail_reg hf))),?_⟩
  filter_upwards [expansion hf] with q hq
  rw [hq,core,he,core]
  ring


end Corner.Shear
