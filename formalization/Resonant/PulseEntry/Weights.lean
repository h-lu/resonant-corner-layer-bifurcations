module
public import Resonant.PulseEntry.Potential
public import Resonant.PulseSum.Threshold

@[expose] public noncomputable section
namespace Corner.PulseEntry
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

lemma tiny (hf : Fast K ρ 2 f) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K,
    LineValue (fun t => f e t h x) 1 := by
  have he := PulseSum.shrink hf.decay (b := 0) (by norm_num) one_pos 0
  have hu := PulseSum.shrink (hf.act none).decay (b := 0) (by norm_num) one_pos 0
  filter_upwards [he,hu,hf.ready] with h he hu hs e x hx
  refine ⟨by simpa using he e x hx,dt ((hs e 0 x hx).differentiableAt (by simp)),?_⟩
  simpa only [Real.rpow_zero,pow_zero,mul_one,act] using hu e x hx

lemma LineValue.shift (hf : LineValue f₁ 1) (ha : |a| ≤ C*b) (hb : 1 ≤ b) :
    LineValue (fun t => a + f₁ t) ((C+1)*b) := by
  have ht := hf.2.1.hasDerivAt.const_add a
  refine ⟨(abs_add_le ..).trans ?_,ht.differentiableAt,?_⟩
  · rw [add_mul,one_mul]
    exact add_le_add ha (hf.1.trans hb)
  rw [ht.deriv,add_mul,one_mul]
  exact hf.2.2.trans (hb.trans (le_add_of_nonneg_left ((abs_nonneg _).trans ha)))

lemma weight_one (d : Data N) (hh : 0 < h) (x : E N) : 1 ≤ weight d h x :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hh.le)

lemma Piece.weight_bound (b₀ : Piece ν d D L W η K P Q U X) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ d.closed,
      c*weight d h x-C ≤ potential d U P Q X e 0 h x ∧
      ∀ i ≤ 1, LineValue (fun t => logged i (potential d U P Q X) e t h x)
        (C*weight d h x) := by
  obtain ⟨c,hc,C,hC,hb⟩ := b₀.prep.pre.weights b₀.geom b₀.prep.tube
  have hf := rise_bound b₀.bound
  refine ⟨c,hc,C+1,by positivity,?_⟩
  filter_upwards [hb,tiny hf,tiny (hf.logged 1),hf.ready,b₀.initial.smooth,small]
    with h hb he hu hs ht hh e x hx
  have hl := hb x hx
  have hm := weight_one d hh.1 x
  rw [split_potential]
  change c * weight d h x - (C+1) ≤ Corner.Z d U h x + rise (path P Q X) e 0 h x ∧ _
  refine ⟨by linarith [hl.1,(abs_le.mp (he e x hx).1).1],fun i hi => ?_⟩
  interval_cases i
  · rw [logged_zero]
    exact (he e x hx).shift ((le_add_of_nonneg_right (abs_nonneg _)).trans hl.2) hm
  have heq : (fun t => logged 1 (PulseBatch.lift (Corner.Z d U) + rise (path P Q X)) e t h x) =
      fun t => logD 1 (fun a => Corner.Z d U a x) h + logged 1 (rise (path P Q X)) e t h x := by
    funext t
    exact log_add (at_h (ht _ hx)) (at_h (slice (hs e t x hx))) _
  rw [heq]
  exact (hu e x hx).shift ((le_add_of_nonneg_left (abs_nonneg _)).trans hl.2) hm

lemma Piece.weights (b₀ : Piece ν d D L W η K P Q U X) (e : ι) :
    Weights (datum d P Q e 0) (path P Q (trial U X) e 0) := by
  obtain ⟨c,hc,C,hC,hb⟩ := b₀.weight_bound
  refine ⟨c,hc,C+C,by positivity,?_⟩
  filter_upwards [hb] with h hb x hx
  obtain ⟨hl,hu⟩ := hb e x hx
  have h₀ := (hu 0 (by decide)).1
  rw [logged_zero] at h₀
  rw [add_mul C]
  exact ⟨(sub_le_sub_left (le_add_of_nonneg_right hC.le) _).trans hl,
    add_le_add h₀ (hu 1 le_rfl).1⟩


end Corner.PulseEntry
