module
public import Resonant.LiftError.Operator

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

lemma restrict (hu : Tame R₀ 𝓜 U₁) (P : ι → Prop) :
    Tame (under R₀ P) 𝓜 U₁ := by
  obtain ⟨C,hc,he⟩ := hu.bound
  refine ⟨hu.real.filter_mono (below _ _),⟨C,hc,he.filter_mono (below _ _)⟩,fun j => ?_⟩
  exact local_pull (σ := id) (hu.localize j)
    (show Tendsto id (degrees (under R₀ P)).l (degrees R₀).l from tendsto_id.mono_left (by
      intro s hs
      exact degrees_iff.mpr ((degrees_iff.mp hs).filter_mono (below _ _)))) (fun _ => rfl)

omit [NormedSpace ℝ Z₀] in
lemma masked (hc : Cost (under R₀ P₁) b₀ r₁) :
    Cost R₀ b₀ (fun i => if P₁ i then r₁ i else 0) := by
  cases b₀
  · obtain ⟨C,hp,d,he⟩ := (show Variation.Growth _ _ _ from hc)
    refine ⟨C,hp,d,?_⟩
    filter_upwards [under_iff.mp he,R₀.pos] with i hi hi'
    by_cases h : P₁ i
    · rw [ite_eq_left h]; exact hi h
    · rw [ite_eq_right h,norm_zero]; exact ⟨le_rfl,by positivity⟩
  · intro K
    filter_upwards [under_iff.mp (hc K),R₀.pos] with i hi hi'
    by_cases h : P₁ i
    · rw [ite_eq_left h]; exact hi h
    · rw [ite_eq_right h,norm_zero]; positivity

lemma cases_path (P : ι → Prop)
    (hp : Path (under R₀ P) y₁ b₀ n g₁)
    (hn : Path (under R₀ (fun i => ¬P i)) y₁ b₀ n g₁) :
    Path R₀ y₁ b₀ n g₁ := by
  refine Run.of_iterated ?_ (fun k hk => ?_)
  · filter_upwards [under_iff.mp hp.reg,under_iff.mp hn.reg] with i hi hi'
    exact (em (P i)).elim hi hi'
  refine ((masked (hp.iterated k hk)).add (masked (hn.iterated k hk))).congr ?_
  exact Eventually.of_forall fun i => by by_cases h : P i <;> simp [h]

lemma panel_error (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true n
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  let T := fun i => |(scaled R₀ (𝓜 j) w₀ i).1| < Rlog (R₀.h i) / 2
  apply cases_path T
  · have hd := below R₀ T
    exact inner_error H hs (restrict hu T) (hf.filter_mono hd) (hg.filter_mono hd)
      (hr.filter_mono hd) (hw.filter_mono hd) j (under_mem R₀ T) n
  · let Q := fun i => ¬T i
    have hd := below R₀ Q
    have ha' : Cost (under R₀ Q) false a₀ :=
      RankOne.pull ha (tendsto_id.mono_left hd) (fun _ => rfl)
    exact outer_error H (restrict hu Q) (restrict hv Q) ha' (hf.filter_mono hd) (hg.filter_mono hd)
      (hw.filter_mono hd) j ((under_mem R₀ Q).mono fun _ h => le_of_not_gt h) n

end Corner.LiftError
