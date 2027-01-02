module
public import Resonant.TubeCost.Transfer

@[expose] public noncomputable section
namespace Corner.TubeCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {Q : ℝ} {F₀ : E N → Line}
open SliceForm (slice weighted_cont weak_cont decompose band_eq)
open RadialCost (potential diagonal radial)
open TangentCost (actual)
variable {P : Params} (H : Ready P v T D U W χ h)

def energy (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N)
    (h l : ℝ) (p : Field N) := ∫ y in D, value v d W h l p y ∂area N

def form (d : Data N) (U : Family N) (h l : ℝ) (u : Field N) :=
  ∫ x in d.Ω, Virial.weak d U h l u u x

lemma value_cont (hd : Geometry d) (hl : Label d D)
    (hc : ContinuousOn (potential v d W h) D) (hp : Surface.C2 D p) (l : ℝ) :
    ContinuousOn (value v d W h l p) D :=
  by
    have he : ContinuousOn (fun y => h • tang d y p) D :=
      (continuousOn_const (c := h)).smul (Surface.grad_cont hd hl hp)
    exact (he.norm.pow 2).add ((hc.sub (continuousOn_const (c := l))).mul (hp.cont.pow 2))

namespace Ready
include H

lemma trial_pair (hp : Surface.C2 D p) :
    let u := trial v T D χ h p
    surfacePair D p p ≤ 2 * Pairing d u u := by
  intro u
  rw [show u = trial v T D χ h p from rfl,
    RadialCost.trial_mass H.cal H.geom T H.label H.cut hp,← integral_const_mul]
  have hc : ContinuousOn (amount v d χ h) D := fun _ hy =>
    (amount_reg H.cal H.geom H.cut (H.label.1 hy) h).continuousAt.continuousWithinAt
  refine setIntegral_mono_on (Surface.integral H.geom H.label (hp.cont.mul hp.cont))
    ((Surface.integral H.geom H.label (hc.mul (hp.cont.pow 2))).const_mul _)
    (Locality.label_compact H.geom H.label).measurableSet ?_
  intro y hy
  have he := mul_le_mul_of_nonneg_right (H.row y (H.label.1 hy)).amount_lo (sq_nonneg (p y))
  change p y * p y ≤ 2 * (amount v d χ h y * p y ^ 2)
  linarith only [he]

lemma above (hc : ContinuousOn (potential v d W h) D)
    (hp : Surface.C2 D p) (he : l ∈ Icc (-P.A) P.gap) :
    form d U h l (trial v T D χ h p) ≤
      (1 + P.right d*h^2) * energy v d D W h l p + P.above d*h^2 * surfacePair D p p := by
  obtain ⟨c,C,hs⟩ := H.setup
  have hu := TangentCost.classical H.cal H.geom T H.label H.cut hp h
  have hi := (Surface.integral H.geom H.label (value_cont H.geom H.label hc hp l)).const_mul
    (1+P.right d*h^2)
  have hj : IntegrableOn (fun y => p y * p y) D (area N) :=
    Surface.integral H.geom H.label (hp.cont.mul hp.cont)
  rw [form,trial_in H.cal H.geom T H.label hs H.cut hp,energy,surfacePair,← integral_const_mul,
    ← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine setIntegral_mono_on (onTube_int H.geom H.label (weak_cont hs hu hu l))
    (hi.add (hj.const_mul _)) (Locality.label_compact H.geom H.label).measurableSet ?_
  intro y hy
  simpa only [sq,onTube,Pi.add_apply] using H.upper hy hp he

lemma below (hc : ContinuousOn (potential v d W h) D)
    (hu : ClassicalField d u) (he : l ∈ Icc (-P.A) P.gap) :
    (1-P.left*h^2)*energy v d D W h l (amplitude v d χ h u) ≤
      form d U h l u + P.below*h^2*Pairing d u u := by
  obtain ⟨c,C,hs⟩ := H.setup
  let F := fun x => Virial.weak d U h l u u x + P.below*h^2*(u x*u x)
  have hf := weak_cont hs hu hu l
  have hg : ContinuousOn (fun x => u x*u x) d.closed := (Counting.cont hu).mul (Counting.cont hu)
  have hh : ContinuousOn F d.closed := hf.add (continuousOn_const.mul hg)
  have hp := TangentCost.amplitude_c2 H.cal H.geom H.label H.cut H.pos hu
  rw [form,Pairing,← integral_const_mul,← integral_add (Counting.int H.geom hf)
    ((Counting.int H.geom hg).const_mul _),energy,← integral_const_mul]
  refine le_trans ?_ (from_label H.geom T H.label hh (fun y hy ho => ?_) ?_)
  · refine setIntegral_mono_on ((Surface.integral H.geom H.label
      (value_cont H.geom H.label hc hp l)).const_mul _) (onTube_int H.geom H.label hh)
      (Locality.label_compact H.geom H.label).measurableSet fun y hy => ?_
    rw [plus H.geom (H.label.1 hy) hf hu]
    exact H.lower hy hu he
  · rw [plus H.geom hy hf hu]
    exact H.other hy ho hu he
  · intro x hx ho
    have h₁ := H.outside x hx ho
    have h₂ := he.2.trans (min_le_right ..)
    have hp := P.below_pos
    unfold Virial.weak
    rw [real_inner_self_eq_norm_sq,mul_assoc (Z .. - _),← sq]
    have : 0 ≤ Z d U h x-l := by linarith
    positivity
end Ready

end Corner.TubeCost
