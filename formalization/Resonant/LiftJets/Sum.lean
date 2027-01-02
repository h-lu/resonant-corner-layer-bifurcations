module
public import Resonant.LiftJets.Phase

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

lemma sum (hc : 0 ≤ C)
    (hd : Path (degrees R₀) (fun p => w₀ p.1) b₀ n d₀) :
    Path R₀ w₀ b₀ n (fun i p => ∑ m ∈ frequencies (R₀.h i) C, d₀ (i,m) p) := by
  have hs := degrees_iff.mp hd.reg
  refine Run.of_iterated (hs.mono fun i hi => ContDiffAt.sum (fun m _ => hi m)) ?_
  intro k hk
  refine (summation hc (hd.iterated k hk)).congr ?_
  filter_upwards [hs] with i hi
  rw [show (fun p => ∑ m ∈ frequencies (R₀.h i) C, d₀ (i,m) p) =
    ∑ m ∈ frequencies (R₀.h i) C, d₀ (i,m) by ext p; rw [Finset.sum_apply]]
  exact iteratedFDeriv_sum_apply (fun m _ => (hi m).of_le (by simp))

lemma synth (hu : Tame R₀ 𝓜 U₁) (j : Fin l)
    (hm : Path (degrees R₀) (fun p => w₀ p.1) b₀ n
      (fun p q => U₁ p.1 j p.2 q.1 q.2.1)) :
    Path R₀ w₀ b₀ n (fun i => values (U₁ i) j) := by
  obtain ⟨C,hc,hf⟩ := hu.bound
  have ha := angular (degree_cost R₀ hc) (fun p => w₀ p.1) n
  refine ((sum hc (hm.mul_left ha)).clm Complex.reCLM).congr ?_
  filter_upwards [hu.real,hf,R₀.pos] with i hi hfi hpos
  refine Eventually.of_forall fun q => congrArg Complex.re ?_
  rw [← CylinderOp.synth_eq hi j q, CylinderOp.expansion hi j (fun _ => hfi.off hpos j) q]
  exact Finset.sum_congr rfl fun m h => by simp only [degree,h,↓reduceIte]

theorem polynomial (hu : Tame R₀ 𝓜 U₁) (w : ι → Slot) (j : Fin l) (n : ℕ) :
    Path R₀ w false n (fun i => values (U₁ i) j) := by
  have hy := (hu.localize j).toJets
  refine synth hu j (meridian hy.rapid ?_ _ n)
  intro k
  obtain ⟨K,hk,he⟩ := hy.sobolev k 0
  exact ⟨K,hk,he⟩

theorem negligible (hu : Tame R₀ 𝓜 U₁) (w : ι → Slot) (j : Fin l)
    (hy : Negligible (degrees R₀) (fun p => U₁ p.1 j p.2)) (n : ℕ) :
    Path R₀ w true n (fun i => values (U₁ i) j) := by
  refine synth hu j (meridian hy.1.rapid ?_ _ n)
  intro k
  obtain ⟨K,hk,he⟩ := hy.sobolev k 0
  refine ⟨_,hk,he.mono fun i hi z x => ?_⟩
  exact (hi z x).trans (le_abs_self _)

end Corner.LiftJets
