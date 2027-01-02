module
public import Resonant.PulseIter.Cancel

@[expose] public noncomputable section
namespace Corner.PulseIter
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

lemma near_two (hf : Ready K f) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e t, ∀ x ∈ K,
    ∀ᶠ z : Point N in 𝓝 ((t,h),x), ContDiffAt ℝ 2 (f e z.1.1 z.1.2) z.2 := by
  filter_upwards [hf] with h hh e t x hx
  filter_upwards [((hh e t x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with ⟨⟨s,r⟩,y⟩ hy
  exact hy.comp (f := fun z => ((s,r),z)) y (contDiffAt_const.prodMk contDiffAt_id)

lemma Solved.local_error (hf : Solved T K U χ P Q X) (hs : Scheme T K U χ)
    (hp : Increments d K P) (hq : Increments d K Q) (hu : Nice d.closed U) :
    LocalEq d.closed (PulseBatch.lift (Corner.residual d U) + PulseBatch.lift (hpwr (-2)) *
      numerator d U (feed T K χ (affine P Q)) (affine P Q) (path P Q X))
      (PulseIter.error d U P Q X) := by
  have he := near_two (lift_ready (ι := ι) hu)
  have hr := near_two (affine_bound hp.toFlat hq.toFlat).ready
  have hv := near_two (hf.bound hs.zone).ready
  filter_upwards [he,hr,hv,small] with h he hr hv hh e t x hx
  have hc : ContinuousAt (fun z : Point N => z.1.2) ((t,h),x) := continuousAt_fst.snd
  filter_upwards [he e t x hx,hr e t x hx,hv e t x hx,hc.eventually (lt_mem_nhds hh.1)]
    with ⟨⟨s,r⟩,y⟩ hu hr hv hh
  have ht : 0 < r := hh
  simp only [view,Pi.add_apply,Pi.mul_apply,PulseBatch.lift,hpwr,Real.rpow_neg ht.le,
    Real.rpow_two]
  have h₀ := exact_residual hs.geom hs.zone (feed_off T K hs.gate (affine P Q)) hf.vanish
    ht hu hr hv
  simp only [div_eq_mul_inv,mul_comm] at h₀
  exact h₀

lemma Solved.numerator (hf : Solved T K U χ P Q X) (hs : Scheme T K U χ)
    (hp : Increments d K P) (hq : Increments d K Q) (a : ℝ) :
    Uniform d.closed a (PulseIter.numerator d U (feed T K χ (affine P Q))
      (affine P Q) (path P Q X)) := by
  have h₁ := (hf.error hs.zone hs.gate a).by_coeff (of_est (denom_bound hs.geom))
    (c := a) (by simp)
  have h₂ := (hs.omission hp hq a).by_coeff (cube_bound _ _) (c := a) (by linarith)
  exact h₁.sub h₂

lemma Solved.residual (hf : Solved T K U χ P Q X) (hs : Scheme T K U χ)
    (hp : Increments d K P) (hq : Increments d K Q) (hu : Nice d.closed U)
    (hr : ∀ a, Est d.closed 0 a (Corner.residual d U)) (a : ℝ) :
    Uniform d.closed a (PulseIter.error d U P Q X) := by
  have he := (hf.numerator hs hp hq (a+2)).by_coeff (of_est (hpwr_est _ 0 (-2)))
    (c := a) (by linarith)
  exact ((lift_est (hr a)).add he).congr (hf.local_error hs hp hq hu)


end Corner.PulseIter
