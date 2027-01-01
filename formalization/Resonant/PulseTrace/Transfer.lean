module
public import Resonant.PulseTrace.Variation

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

lemma variation_germ {F G : ℝ → Field N} (hf : FieldVariation d K F p)
    (he : ∀ t, ∀ y ∈ K, G t =ᶠ[𝓝 y] F t) : FieldVariation d K G p := by
  refine ⟨hf.1,FiniteMean.first_congr hf.2.1 (Eventually.of_forall fun t _ hx =>
    (he t _ hx).eq_of_nhds),hf.2.2.1.mono fun t ht _ hx =>
      (ht _ hx).congr_of_eventuallyEq (he t _ hx),?_,?_⟩
  · intro k
    exact FiniteMean.first_congr (hf.2.2.2.1 k) (Eventually.of_forall fun t _ hx =>
      ((he t _ hx).iteratedFDeriv ℝ k).eq_of_nhds)
  intro hs k
  exact FiniteMean.first_congr (hf.2.2.2.2 hs k) (Eventually.of_forall fun t _ hx =>
    Zoom.cov_congr d (he t _ hx.1) _ _)

lemma add_trace {F G : ℝ → Field N} (hd : Geometry d) (hp : Smooth d.surface p)
    (hf : Joint d F) (he : ∀ t, ∀ y ∈ d.surface, G t =ᶠ[𝓝 y] p + F t)
    (hy : y ∈ d.surface) (ha : covNorm d p j y ≤ A)
    (hb : covNorm d (F 0) j y ≤ B) (hc : covNorm d (FirstTrace.speed F) j y ≤ B) :
    LineField d d.surface G (fun q => covNorm d q j y) (A+B) := by
  have hu : Joint d (fun t => p + F t) := fun t x hx =>
    ((hp _ hx).comp (f := Prod.snd) (t,x) contDiffAt_snd).add (hf t x hx)
  have hv : FirstTrace.speed (fun t => p + F t) = FirstTrace.speed F := by
    ext x
    simp [FirstTrace.speed]
  have hw := hu.variation hd
  rw [hv] at hw
  refine ⟨fun x hx => (FirstTrace.section_smooth (hu 0 x hx)).congr_of_eventuallyEq
    (he 0 x hx),?_,_,variation_germ hw he,?_⟩
  · change covNorm d (G 0) j y ≤ A+B
    rw [norm_germ d (he 0 y hy)]
    exact (norm_add hd hy (hp _ hy) (FirstTrace.section_smooth (hf 0 _ hy)) j).trans
      (add_le_add ha hb)
  exact hc.trans (le_add_of_nonneg_left ((Real.sqrt_nonneg _).trans ha))

lemma two_norms (hd : Geometry d) (hf : Uniform d.surface a f) (j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e,
      Joint d (fun t => f e t h) ∧ ∀ y ∈ d.surface,
      covNorm d (f e 0 h) j y ≤ C*h^a ∧
      covNorm d (FirstTrace.speed (fun t => f e t h)) j y ≤ C*h^a := by
  obtain ⟨A,hA,ha⟩ := cov_est hd hf j
  obtain ⟨B,hB,hb⟩ := cov_est hd (hf.act none) j
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hb,small,hf.ready] with h ha hb hh hs e
  have ht := Real.rpow_nonneg hh.1.le a
  exact ⟨fun t _ hy => hs.line hy e t,fun y hy =>
    ⟨(ha e y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht),
      (hb e y hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht)⟩⟩


end Corner.PulseTrace
