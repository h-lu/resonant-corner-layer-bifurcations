module
public import Resonant.PacketMass.Physical

@[expose] public noncomputable section
namespace Corner.LiftJets
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}
open ChartMeasure
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}
open PacketBounds ModelTail
variable {U₁ U₂ : ι → Packet l} {C : ℝ}
variable {g₁ g₂ : ι → Field N}
open PacketMass
variable {a₀ : ι → ℝ} {Y₀ : ι → Wave} {q₀ : ι → Slot} {d₀ : ι × ℤ → Slot → ℂ}

def waveProj : Slot →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

def azimuth : Slot →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma angular (ha : Cost R₀ false a₀) (w : ι → Slot) (n : ℕ) :
    Path R₀ w false n (fun i p => phase (a₀ i * p.2.2)) := by
  refine Run.pre (σ := w) (f := fun i t => phase (a₀ i * t)) azimuth
    (Run.of_iterated (Eventually.of_forall fun i =>
      (Orbit.phase_smooth.comp (contDiff_const.mul contDiff_id)).contDiffAt) ?_)
  intro k hkn
  clear hkn
  have hk : Cost R₀ false (fun i => a₀ i ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using Cost.const R₀ (1 : ℝ)
    | succ k ih => simpa only [pow_succ] using ih.mul ha
  refine Cost.of_le hk (Eventually.of_forall fun i => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Orbit.phase_it,norm_mul,norm_pow,
    Orbit.phase_norm,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,mul_one,norm_pow]

def degree (R : Regime ι) (C : ℝ) (p : ι × ℤ) : ℝ :=
  if p.2 ∈ frequencies (R.h p.1) C then p.2 else 0

lemma degree_cost (R : Regime ι) (hc : 0 ≤ C) : Cost (degrees R) false (degree R C) := by
  refine Cost.of_le (show Rate (degrees R) false _ from freq_growth (degrees R) hc) ?_
  apply degrees_iff.mpr
  filter_upwards [R.pos] with i hi m
  change ‖degree R C (i,m)‖ ≤ C/R.h i+1
  unfold degree
  split_ifs with hm
  · have he := frequency_bound hi hc (m := m) hm
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at he
    exact (Real.norm_eq_abs _).le.trans he
  · rw [norm_zero]; positivity

lemma meridian (hs : ∀ᶠ i in R₀.l, rapidWave (Y₀ i))
    (he : ∀ k, ∃ K, Rate R₀ b₀ K ∧ ∀ᶠ i in R₀.l, WaveError (Y₀ i) k 0 (K i))
    (w : ι → Slot) (n : ℕ) :
    Path R₀ w b₀ n (fun i p => Y₀ i p.1 p.2.1) := by
  refine Run.pre (σ := w) (f := fun i => Function.uncurry (Y₀ i)) waveProj
    (Run.of_iterated (hs.mono fun _ hi => hi.1.contDiffAt) ?_)
  intro k _
  obtain ⟨K,hk,hb⟩ := he k
  refine Cost.of_le hk (hb.mono fun i hi => ?_)
  have hv := hi (w i).1 (w i).2.1
  rw [pow_zero,one_mul] at hv
  exact hv

end Corner.LiftJets
