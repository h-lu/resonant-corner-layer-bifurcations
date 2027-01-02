module
public import Resonant.PulsePrep.Average

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}

lemma parts (hd : Geometry d) (hf : ClassicalField d f) (hg : ClassicalField d g) :
    Pairing d (Lap f) g = -(∫ x in d.Ω, ⟪gradient f x,gradient g x⟫) := by
  obtain ⟨_,hw⟩ := classical hd (f := g) fun _ hx => (hg.1 _ hx).of_le (by decide)
  have hi : IntegrableOn (fun x => Lap f x * g x) d.Ω :=
    Counting.int hd ((Physical.lap_cont hf.1).mul (Counting.cont hg))
  have hj : IntegrableOn (fun x => ⟪gradient f x,gradient g x⟫) d.Ω :=
    Counting.int hd ((Counting.grad hf).inner (𝕜 := ℝ) (Counting.grad hg))
  apply eq_neg_of_add_eq_zero_left
  rw [Pairing,← integral_add hi hj]
  exact Physical.green hd hf hw.sobolev

lemma exchange (hd : Geometry d) (hf : ClassicalField d f) (hg : ClassicalField d g) :
    Pairing d f (Lap g) = Pairing d (Lap f) g := by
  rw [Compression.pair_symm,parts hd hg hf,parts hd hf hg]
  simp_rw [real_inner_comm (gradient f _)]

def fast (h : ℝ) (g : Field N) := fun x => -(h^2) * Lap g x

def direct (A : Frame d D ρ) (χ : Line) (U : Family N) (h b : ℝ) :=
  fun x => (b - Z d U h x) * A.first χ h 1 x

lemma first_classical (hd : Geometry d) (hl : Label d D) (A : Frame d D ρ)
    (hc : ContDiff ℝ ∞ χ) (h : ℝ) (hψ : Smooth d.Ω ψ) :
    ClassicalField d (A.first χ h ψ) := by
  refine ⟨fun _ _ => (A.first_reg hd hl hc hψ h).contDiffAt.of_le (by simp),?_⟩
  intro x hx e _
  have ho : x ∉ Locality.strip d D A.outer := fun he =>
    hx.2 (hd.isOpen.interior_eq.symm ▸ (Locality.strip_domain hd hl A.inner.stop he) : x ∈ interior d.Ω)
  have hz : A.first χ h ψ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [A.inner.off ho] with z hz
    simp [Frame.first,hz]
  rw [hz.fderiv_eq,fderiv_const_apply]
  rfl

lemma fast_eq (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hm : Mode d h (U h) b ψ) (he : ClassicalField d (A.first χ h ψ)) :
    Pairing d ψ (fast h (A.first χ h ψ)) = meanSq d (direct A χ U h b) ψ := by
  have h₁ : Pairing d ψ (fast h (A.first χ h ψ)) =
      -(h^2) * Pairing d ψ (Lap (A.first χ h ψ)) := by
    simp only [Pairing,fast,mul_left_comm (ψ _) (-(h^2)),integral_const_mul]
  rw [h₁,exchange hd hm.1 he,Pairing,← integral_const_mul,meanSq]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  simp only [direct,Frame.first,Pi.mul_apply,Pi.one_apply]
  linear_combination -(A.gate x * ψ x * (A.factor x * rescale χ A.phase h x)) *
    Locality.mode_eq hd hh hu hm (subset_closure hx)


end Corner.PulsePrep
