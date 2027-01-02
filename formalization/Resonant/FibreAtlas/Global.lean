module
public import Resonant.FibreAtlas.Inner
public import Resonant.LiftError.Cases
public import Resonant.LiftError.Cover
public import Resonant.LiftError.Uniform

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.LiftError.Cases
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

lemma axial_panel_error (hmild : FibreAtlas.Mild δ U) (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true 0
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  let T := fun i => |(scaled R₀ (𝓜 j) w₀ i).1| < Rlog (R₀.h i) / 2
  apply cases_path T
  · have hd := below R₀ T
    exact axial_inner_error hmild H hs (restrict hu T) (hf.filter_mono hd) (hg.filter_mono hd)
      (hr.filter_mono hd) (hw.filter_mono hd) j (under_mem R₀ T)
  · let Q := fun i => ¬T i
    have hd := below R₀ Q
    have ha' : Cost (under R₀ Q) false a₀ :=
      RankOne.pull ha (tendsto_id.mono_left hd) (fun _ => rfl)
    exact axial_outer_error hmild H (restrict hu Q) (restrict hv Q) ha' (hf.filter_mono hd) (hg.filter_mono hd)
      (hw.filter_mono hd) j ((under_mem R₀ Q).mono fun _ h => le_of_not_gt h)
end Corner.LiftError

-- Fibre-weighted version of Resonant.LiftError.Cover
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

lemma axial_on_piece (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (R : Regime ι)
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

lemma axial_piecewise (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (ho : ∀ᶠ i in R₀.l, ∀ x ∉ Locality.strip δ Γ (ε/2), g₁ i =ᶠ[𝓝 x] 0)
    (hp : ∀ (j : Fin l) (w : ι → Slot), Panel (under R₀ (Here δ P₀ ε y₁ j)) w ε →
      Path (under R₀ (Here δ P₀ ε y₁ j)) (fun i => tube δ (P₀ j) (w i)) b₀ n g₁) :
    Path R₀ y₁ b₀ n g₁ := by
  apply cover Finset.univ (Here δ P₀ ε y₁)
  · intro j _
    obtain ⟨w,hw,he⟩ := axial_on_piece H R₀ y₁ j
    exact at_congr (hp j w hw) he
  filter_upwards [ho] with i hi hn
  refine hi _ (fun hx => ?_)
  have ht : y₁ i ∈ Locality.band δ Γ ε := Locality.strip_sub (half_lt_self H.pos) hx
  rw [axial_split_domain H.toAxialAssembly] at ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  exact hn j (Finset.mem_univ _) hj
end Corner.LiftError

-- Fibre-weighted version of Resonant.LiftError.Uniform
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

theorem axial_global (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i)) (n : ℕ) :
    Spatial R₀ false δ n g₁ := by
  refine (of_paths H.geometry (fun y => axial_piecewise H (hf.mono fun _ h => away h) ?_)).2
  intro j w hw
  let T := Here δ P₀ ε y j
  exact LiftJets.axial_physical H (restrict hu T) (hf.filter_mono (below R₀ T)) hw j (by simp) n

theorem axial_global_error (hmild : FibreAtlas.Mild δ U) (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i)) :
    let F := fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)
    (∀ᶠ i in R₀.l, Smooth δ.closed (F i)) ∧ Spatial R₀ true δ 0 F := by
  apply of_paths H.geometry
  intro y
  refine axial_piecewise H ?_ ?_
  · exact (hf.and hg).mono fun i h => away_error h.1 h.2 U β (a₀ i)
  intro j w hw
  let T := Here δ P₀ ε y j
  have hd := below R₀ T
  have ha' : Cost (under R₀ T) false a₀ := RankOne.pull ha (tendsto_id.mono_left hd) (fun _ => rfl)
  exact axial_panel_error hmild H hs (restrict hu T) (restrict hv T) ha' (hf.filter_mono hd) (hg.filter_mono hd)
    (hr.filter_mono hd) hw j

lemma axial_obtain_lift (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (hu : Tame R₀ 𝓜 U₁) :
    ∃ g : ι → Field N, ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g i) := by
  choose! g hg using fun i (hi : AxialReady ν δ Γ U P₀ 𝓜 β ε (R₀.h i)) (hr : RealPacket 𝓜 (U₁ i)) =>
    PacketLift.axial_raise hi hr
  exact ⟨g,((R₀.down.eventually H.ready).and hu.real).mono fun i h => hg i h.1 h.2⟩
end Corner.LiftError
