module
public import Resonant.LiftError.Cases

@[expose] public noncomputable section
namespace Corner.LiftError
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
open LiftJets
variable {y₁ : ι → E N}
open Coverage
variable {P₁ : ι → Prop} {r₁ : ι → Z₀}

lemma cover (I : Finset (Fin l)) (P : Fin l → ι → Prop)
    (hp : ∀ j ∈ I, Path (under R₀ (P j)) y₁ b₀ n g₁)
    (ho : ∀ᶠ i in R₀.l, (∀ j ∈ I, ¬P j i) → g₁ i =ᶠ[𝓝 (y₁ i)] 0) :
    Path R₀ y₁ b₀ n g₁ := by
  induction I using Finset.induction_on generalizing R₀ with
  | empty =>
    exact (Run.fixed (Cost.zero R₀ b₀)).congr (ho.mono fun i hi => hi (by simp))
  | @insert j I _ ih =>
    apply cases_path (P j) (hp j (Finset.mem_insert_self ..))
    let R := under R₀ (fun i => ¬P j i)
    refine ih (R₀ := R) (fun k hk => ?_) ?_
    · have hl : (under R (P k)).l ≤ (under R₀ (P k)).l :=
        inf_le_inf (below _ _) le_rfl
      exact (hp k (Finset.mem_insert_of_mem hk)).pull (σ := id)
        (tendsto_id.mono_left hl) (fun _ => rfl)
    · apply under_iff.mpr
      filter_upwards [ho] with i hi hj ht
      exact hi (by simpa only [Finset.forall_mem_insert] using And.intro hj ht)

def Here (δ : Data N) (P₀ : Feet N l) (ε : ℝ) (y : ι → E N) (j : Fin l) (i : ι) :=
  y i ∈ Locality.band δ (image (P₀ j)) ε

lemma on_piece (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (R : Regime ι)
    (y : ι → E N) (j : Fin l) :
    ∃ w, Panel (under R (Here δ P₀ ε y j)) w ε ∧
      y =ᶠ[(under R (Here δ P₀ ε y j)).l] (fun i => tube δ (P₀ j) (w i)) := by
  choose! w hw he using fun i (hi : Here δ P₀ ε y j i) =>
    represent (H.sector j).toLayout (y i) hi
  refine ⟨w,under_iff.mpr ?_,under_iff.mpr ?_⟩
  · exact Eventually.of_forall fun i hi => by
      obtain ⟨ha,hb,hc⟩ := hw i hi
      exact ⟨⟨Ioo_subset_Icc_self ha,Ico_subset_Icc_self hb,Ico_subset_Icc_self hc⟩,abs_lt.mpr ha⟩
  · exact Eventually.of_forall fun i hi => (he i hi).symm

lemma piecewise (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (ho : ∀ᶠ i in R₀.l, ∀ x ∉ Locality.strip δ Γ (ε/2), g₁ i =ᶠ[𝓝 x] 0)
    (hp : ∀ (j : Fin l) (w : ι → Slot), Panel (under R₀ (Here δ P₀ ε y₁ j)) w ε →
      Path (under R₀ (Here δ P₀ ε y₁ j)) (fun i => tube δ (P₀ j) (w i)) b₀ n g₁) :
    Path R₀ y₁ b₀ n g₁ := by
  apply cover Finset.univ (Here δ P₀ ε y₁)
  · intro j _
    obtain ⟨w,hw,he⟩ := on_piece H R₀ y₁ j
    exact at_congr (hp j w hw) he
  filter_upwards [ho] with i hi hn
  refine hi _ (fun hx => ?_)
  have ht : y₁ i ∈ Locality.band δ Γ ε := Locality.strip_sub (half_lt_self H.pos) hx
  rw [split_domain H.toAssembly] at ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  exact hn j (Finset.mem_univ _) hj

end Corner.LiftError
