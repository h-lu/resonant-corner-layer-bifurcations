module
public import Resonant.Scalar.Domain

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {p : Param A} {a s u l r y : ℝ} {z : ℂ}

lemma Around.near (h : Around p a s r) (hc : ∀ᶠ p' in 𝓝 p, Center p') :
    ∀ᶠ w : State A in 𝓝 (p,a,s), Around w.1 w.2.1 w.2.2 r := by
  have hs : ContinuousAt (fun w : State A => w.2.2) (p,a,s) := continuousAt_snd.snd
  have hm : ContinuousAt (fun w : State A => |(form A).bottom w.1 w.2.2|) (p,a,s) :=
    ((hs.pow 2).mul (h.center.value.continuousAt.comp (f := Prod.fst) continuousAt_fst)).abs
  filter_upwards [continuousAt_snd.fst.eventually (lt_mem_nhds h.horizontal),
    hs.eventually (lt_mem_nhds h.vertical),
    (hs.mul_const (series A).r).eventually (lt_mem_nhds h.inside),continuousAt_fst.eventually hc,
    hm.eventually (gt_mem_nhds h.bound)] with w ha hs hi hc' hb
  exact ⟨ha,hs,h.radius,hi,hc',hb⟩

lemma LineAt.near (h : LineAt p a s u l y) (hs : 0 < s)
    (hx : ∀ᶠ x in 𝓝 (p,y/s), RealAt x) (hμ : ContDiffAt ℝ ω level (p,y/s)) :
    ∀ᶠ w : State A × ℝ in 𝓝 ((p,a,s),y), LineAt w.1.1 w.1.2.1 w.1.2.2 u l w.2 := by
  let T := fun w : State A × ℝ => (w.1.1,w.2/w.1.2.2)
  have ht : ContinuousAt T ((p,a,s),y) :=
    continuousAt_fst.fst.prodMk_nhds (continuousAt_snd.div continuousAt_fst.snd.snd hs.ne')
  have hi : ContinuousAt (fun w : State A × ℝ => |(form A).back w.1.1 w.1.2.1 w.1.2.2 w.2|)
      ((p,a,s),y) :=
    (continuousAt_fst.snd.fst.mul (h.real.inv.continuousAt.comp (f := T) ht)).abs
  have hm : ContinuousAt (fun w : State A × ℝ => |mu w.1.1 w.1.2.2 w.2|) ((p,a,s),y) :=
    (continuousAt_fst.snd.snd.mul (ContinuousAt.comp (g := level) (f := T) hμ.continuousAt ht)).abs
  filter_upwards [ht.eventually hx,hi.eventually (gt_mem_nhds h.preimage),
    hm.eventually (gt_mem_nhds h.bound)] with w hw hx' hm'
  exact ⟨hw,hx',hm'⟩

lemma disk_near (p : Param A) (a : ℝ) (hs : 0 < s)
    (hc : ∀ᶠ w in 𝓝 (p,z/(s:ℂ)), ContDiffAt ℝ ω (Function.uncurry (series A).level) w) :
    ∀ᶠ w : State A × ℂ in 𝓝 ((p,a,s),z), DiskAt w.1.1 w.1.2.2 w.2 := by
  have ht : ContinuousAt (fun w : State A × ℂ => (w.1.1,w.2/(w.1.2.2:ℂ))) ((p,a,s),z) :=
    continuousAt_fst.fst.prodMk_nhds (continuousAt_snd.div
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst.snd.snd)
      (Complex.ofReal_ne_zero.mpr hs.ne'))
  exact ht.eventually hc

lemma interior (h : Around p a s r) (hc : ∀ᶠ p' in 𝓝 p, Center p')
    (hr : ∀ y : ℝ, |y| ≤ r → LineAt p a s u l y ∧ (∀ᶠ x in 𝓝 (p,y/s), RealAt x) ∧
      ContDiffAt ℝ ω level (p,y/s))
    (hd : ∀ z : ℂ, ‖z‖ ≤ r → ∀ᶠ w in 𝓝 (p,z/(s:ℂ)),
      ContDiffAt ℝ ω (Function.uncurry (series A).level) w) : Interior p a s u l r := by
  have h₁ : ∀ᶠ w : State A in 𝓝 (p,a,s),
      ∀ y ∈ Icc (-r) r, LineAt w.1 w.2.1 w.2.2 u l y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨he,hx,hμ⟩ := hr y (abs_le.mpr hy)
    exact he.near h.vertical hx hμ
  have h₂ : ∀ᶠ w : State A in 𝓝 (p,a,s),
      ∀ z ∈ closedBall (0:ℂ) r, DiskAt w.1 w.2.2 z :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (fun z hz => disk_near p a h.vertical (hd z (by simpa using hz)))
  filter_upwards [h.near hc,h₁,h₂] with w hw h₁ h₂
  exact ⟨hw,fun y hy => h₁ y (abs_le.mp hy),fun z hz => h₂ z (by simpa using hz)⟩

end Corner.ScalarModel
