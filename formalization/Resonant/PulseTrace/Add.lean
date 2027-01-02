module
public import Resonant.PulseTrace.Frame

@[expose] public noncomputable section
namespace Corner.PulseTrace
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace
open NormalODE

lemma frame_add (v : Fin i → E N) (hn : ContDiffAt ℝ (↑i) d.normal y)
    (hp : ContDiffAt ℝ (↑i) p y) (hq : ContDiffAt ℝ (↑i) q y) :
    NormalODE.frame d (p+q) i y v =
      NormalODE.frame d p i y v + NormalODE.frame d q i y v := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [frame_succ,frame_succ,frame_succ,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    let w := fun a : Fin i => NormalODE.axis (I a)
    have he : (fun z => NormalODE.frame d (p+q) i z w) =ᶠ[𝓝 y]
        (fun z => NormalODE.frame d p i z w) + (fun z => NormalODE.frame d q i z w) := by
      filter_upwards [hn.eventually (by simp),hp.eventually (by simp),hq.eventually (by simp)]
        with z hn hp hq
      exact ih _ (hn.of_le (by simp)) (hp.of_le (by simp)) (hq.of_le (by simp))
    rw [he.fderiv_eq,fderiv_add ((frame_smooth (j := 1) w hn hp).differentiableAt (by simp))
      ((frame_smooth (j := 1) w hn hq).differentiableAt (by simp)),add_apply,mul_add]

lemma norm_add (hd : Geometry d) (hy : y ∈ d.surface) (hp : ContDiffAt ℝ ∞ p y)
    (hq : ContDiffAt ℝ ∞ q y) (k : ℕ) :
    covNorm d (p+q) k y ≤ covNorm d p k y + covNorm d q k y := by
  have hn := (Zoom.normal_inf hd hy).of_le (by simp : (k:ℕ∞ω) ≤ ∞)
  have hp' := hp.of_le (by simp : (k:ℕ∞ω) ≤ ∞)
  have hq' := hq.of_le (by simp : (k:ℕ∞ω) ≤ ∞)
  have he : Zoom.slots d (p+q) k y = Zoom.slots d p k y + Zoom.slots d q k y := by
    ext I
    change cov d (p+q) k y _ = cov d p k y _ + cov d q k y _
    rw [frame_cov (g := p+q) _ hn (hp'.add hq'),frame_cov _ hn hp',frame_cov _ hn hq',frame_add _ hn hp' hq']
  rw [Zoom.cov_eq,Zoom.cov_eq,Zoom.cov_eq,he]
  exact norm_add_le ..


end Corner.PulseTrace
