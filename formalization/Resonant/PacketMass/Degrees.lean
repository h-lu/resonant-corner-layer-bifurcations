module
public import Resonant.PacketMass.Trim

@[expose] public noncomputable section
namespace Corner.PacketMass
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


lemma summation {X : Type} [NormedAddCommGroup X] {f : ι × ℤ → X} (hc : 0 ≤ C)
    (hf : Cost (degrees R₀) b₀ f) :
    Cost R₀ b₀ (fun i => ∑ m ∈ frequencies (R₀.h i) C, f (i,m)) := by
  let L (i) := frequencies (R₀.h i) C
  have hn (i) : (L i).Nonempty := ⟨0,member.mpr (by simp)⟩
  choose q hq hmax using fun i => Finset.exists_max_image (L i) (fun m => ‖f (i,m)‖) (hn i)
  have hq' : Cost R₀ b₀ (fun i => f (i,q i)) :=
    RankOne.pull hf (into tendsto_id q) (fun _ => rfl)
  refine Cost.of_le (Rate.prod (show Rate R₀ false _ from count R₀ hc) hq'
    (Eventually.of_forall fun _ => norm_nonneg _)) ?_
  exact Eventually.of_forall fun i => (norm_sum_le ..).trans <| calc
    _ ≤ ∑ _m ∈ L i, ‖f (i,q i)‖ := Finset.sum_le_sum (hmax i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma tame_trim (hm : ∀ j, ModelSmooth (𝓜 j)) (hu : Tame R₀ 𝓜 U₁) :
    Tame R₀ 𝓜 (fun i => trimmed 𝓜 (R₀.h i) (U₁ i)) := by
  obtain ⟨C,hc,he⟩ := hu.bound
  refine ⟨?_,⟨C,hc,he.mono fun _ hi j m h => off (hi j m h)⟩,fun j => ?_⟩
  · filter_upwards [hu.real,eventually_all.mpr (fun j => R₀.down.eventually (Strip.valid (hm j)))]
      with i hi hd
    exact real hd hi
  · exact (hu.localize j).trimmed (hm j) (c := 2) (by norm_num)

lemma pair_flat (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂)
    (hz : ∀ j, Cost (degrees R₀) true (fun p => waveNorm (U₁ p.1 j p.2))) :
    Cost R₀ true (fun i => packetPair (U₁ i) (U₂ i)) := by
  obtain ⟨C,hc,he⟩ := hu.bound
  unfold packetPair
  apply Cluster.sum_cost
  intro j
  have hq : Cost (degrees R₀) true (fun p => (bracket (U₁ p.1 j p.2) (U₂ p.1 j p.2)).re) := by
    refine Cost.of_le ((hz j).mul ((hv.localize j).toJets.cost [])) ?_
    apply degrees_iff.mpr
    filter_upwards [hu.real,hv.real] with i hi hj m
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((Quartic.norm_bound
      (Packets.rapid hi j m) (Packets.rapid hj j m)).trans ?_)
    exact le_abs_self _
  apply (summation hc hq).congr
  filter_upwards [R₀.pos,hv.real,he] with i hi hj hk
  exact PacketBounds.pair_eq hj hi hk j


end Corner.PacketMass
