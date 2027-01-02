module
public import Resonant.Azimuthal.Response

@[expose] public noncomputable section
namespace Corner.AngularMass
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}
open PacketLift
variable {ν : Normal} {j : Fin l}
open Azimuthal
open PacketMass (μ Total point)
variable {r : ℝ} {d₁ d₂ : ℝ × ℝ} {k : ℕ}

def slab (r : ℝ) : Set Total := (Icc (-r) r ×ˢ univ) ×ˢ univ

lemma domain (r : ℝ) :
    μ.restrict (slab r) = (volume : Measure Total).restrict
      ((Icc (-r) r ×ˢ Ico 0 period) ×ˢ Ico 0 period) := by
  unfold slab PacketMass.μ meridianMeasure circleMeasure
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,Measure.prod_restrict,Measure.prod_restrict]
  rfl

lemma compact_int (hc : Continuous φ) (ho : ∀ p, r ≤ |p.1| → φ p = 0) :
    Integrable (φ ∘ point) μ := by
  have he : Function.support (φ ∘ point) ⊆ slab r := by
    intro p hp
    have ht : |p.1.1| < r := lt_of_not_ge fun ht => hp (ho (point p) ht)
    exact ⟨⟨abs_le.mp ht.le,mem_univ _⟩,mem_univ _⟩
  rw [← integrableOn_iff_integrable_of_support_subset he,IntegrableOn,domain]
  have hp : Continuous point := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  exact ((hc.comp hp).continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
    (Set.prod_mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self) Ico_subset_Icc_self)

lemma prod_int (hf : Waveform M h φ) (hg : Waveform M h ψ) :
    Integrable ((φ * ψ) ∘ point) μ :=
  compact_int (hf.smooth.continuous.mul hg.smooth.continuous) (r := Rlog h)
    (fun p hp => by rw [Pi.mul_apply,hf.off p hp,zero_mul])

lemma sq_int (hf : Waveform M h φ) :
    Integrable (fun p => (φ (point p))^2) μ := by
  simp only [sq]
  exact prod_int hf hf

def fiber (φ : Slot → ℝ) (p : ℝ × ℝ) :=
  period⁻¹ * ∫ t, φ (p.1,p.2,t)^2 ∂circleMeasure

lemma fiber_int (hf : Waveform M h φ) : Integrable (fiber φ) meridianMeasure :=
  (sq_int hf).integral_prod_left.const_mul _

end Corner.AngularMass
