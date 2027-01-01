module
public import Resonant.Travel.Density

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

lemma Trial.interval (P : Trial R v S U a δ B D F) :
    ∀ᶠ i in R.l, ∃ ε, R.h i ∈ Ioo 0 ε ∧ Crossing.Interval (B i) (reference U B D i) ε := by
  obtain ⟨ε,he,hv⟩ := (nhdsGT_basis 0).mem_iff.mp P.setup.refs.some.common
  filter_upwards [P.mem,P.label,R.down.eventually (Ioo_mem_nhdsGT he)] with i hm hl hi
  refine ⟨ε,hi,fun h hh => ?_⟩
  have hs := (hv hh _ hm _ hl).1
  refine ⟨hh.1,⟨fun x hx => ?_,hs.1⟩,hs.2⟩
  exact ((hs.2 x hx).comp (f := fun x => (h,x)) x
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

lemma Trial.speed (P : Trial R v S U a δ B D F) :
    ∀ᶠ i in R.l, Same (B i).d (F i (R.h i)) (reference U B D i (R.h i)) →
    ∀ j b φ, Ordered (B i).d (R.h i) (F i (R.h i)) j b →
      Count (B i).d (R.h i) (F i (R.h i)) {b} 1 →
      Mode (B i).d (R.h i) (F i (R.h i)) b φ →
      speedForm (B i).d (reference U B D i) (R.h i) φ =
        rate (B i).d (reference U B D i) (R.h i) b φ ∧
      ∃ l, l (R.h i) = b ∧ SimpleSpeed (B i).d (reference U B D i) (R.h i) j φ l := by
  filter_upwards [P.interval,P.virial] with i hi hr he j b φ ho hc hm
  obtain ⟨ε,ht,hs⟩ := hi
  have hm' := mode_same he hm
  exact ⟨speed_density (B i).ok ht.1 hr hm',Isolate.speed_at_ordered hs ht (order_same he ho)
    (count_same he hc) hm'⟩

namespace Joined
variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

lemma rate_close : Cost R true (fun i =>
    rate (B i).d (reference U B D i) (R.h i) (α i) (Y i) -
    rate (B' i).d (reference V B' D i) (R.h i) (β i) (W i)) := by
  have h₁ := integrate H.link.left.setup.data H.link.left.mem H.link.closure H.density_match
  have h₂ := (H.left.far H.link.pos).sub (H.right.far H.link.pos)
  have h₃ := H.close.mul_left (Cost.const _ (2:ℝ))
  refine ((h₃.add h₁).add h₂).congr ?_
  filter_upwards [H.left.integrable,H.right.integrable,H.link.cut,H.link.left.label,
    H.link.subset,H.link.subset',H.link.tubes] with i hi hj hf hl hs hs' he
  have hm := (band_open (B i).ok hl (hf.lt.trans hf.stop)).measurableSet
  simp only [Pi.sub_apply,rate,← he]
  rw [integral_sub (hi.mono_set hs) (hj.mono_set hs'),
    setIntegral_sdiff hm hi hs,setIntegral_sdiff hm hj hs']
  dsimp only [integrand,domain]
  ring

lemma speeds (K : ℝ) :
    ∀ᶠ i in R.l, Same (B i).d (F i (R.h i)) (reference U B D i (R.h i)) →
      Same (B' i).d (G i (R.h i)) (reference V B' D i (R.h i)) →
      |speedForm (B i).d (reference U B D i) (R.h i) (Y i) -
        speedForm (B' i).d (reference V B' D i) (R.h i) (W i)| ≤ R.h i^K ∧
      ∃ l m, l (R.h i) = α i ∧ m (R.h i) = β i ∧
        SimpleSpeed (B i).d (reference U B D i) (R.h i) (I i) (Y i) l ∧
        SimpleSpeed (B' i).d (reference V B' D i) (R.h i) (I i) (W i) m ∧
        |logD 1 l (R.h i) - logD 1 m (R.h i)| ≤ R.h i^K := by
  filter_upwards [H.event,H.rate_close K,H.link.left.speed,H.link.right.speed]
    with i hi he h₁ h₂ hs ht
  obtain ⟨hl,l,h₀,hp⟩ := h₁ hs _ _ _ hi.1.left.ord hi.1.left.simple hi.2.1
  obtain ⟨hm,m,hm',hq⟩ := h₂ ht _ _ _ hi.1.right.ord hi.1.right.simple hi.2.2
  rw [hl,hm]
  exact ⟨he,l,m,h₀,hm',hp,hq,by rw [hp.2.2.2,hq.2.2.2,hl,hm]; exact he⟩

end Joined

end Corner.Travel
