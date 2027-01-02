module
public import Resonant.LiftError.Cover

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

lemma of_paths (hd : Geometry δ) (h : ∀ y : ι → E N, Path R₀ y b₀ n g₁) :
    (∀ᶠ i in R₀.l, Smooth δ.closed (g₁ i)) ∧ Spatial R₀ b₀ δ n g₁ := by
  have hs : ∀ᶠ i in R₀.l, Smooth δ.closed (g₁ i) := by
    have he (i : ι) (hi : ¬Smooth δ.closed (g₁ i)) :
        ∃ x, x ∈ δ.closed ∧ ¬ContDiffAt ℝ ∞ (g₁ i) x := by
      unfold Smooth at hi
      push Not at hi
      exact hi
    choose! y _ hy using he
    filter_upwards [(h y).reg] with i hi
    exact by_contra fun hn => hy i hn hi
  refine ⟨hs,?_⟩
  obtain ⟨x,hx⟩ := hd.interior_nonempty
  have he (i) (hi : Smooth δ.closed (g₁ i)) :=
    hd.compact.exists_isMaxOn ⟨x,subset_closure hx⟩
      (f := fun x => ‖iteratedFDeriv ℝ n (g₁ i) x‖)
      (fun y hy => ((hi _ hy).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt)
  choose! y _ hy using he
  refine ⟨_,(h y).iterated n le_rfl,?_⟩
  exact hs.mono fun i hi _ hx => hy i hi hx

lemma away (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (x : E N) (hx : x ∉ Locality.strip δ Γ (ε/2)) :
    u₁ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.support x) hx)

lemma away_error (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (hg : Raised δ Γ P₀ 𝓜 ε h v u₂)
    (U : Family N) (β : Field N) (b : ℝ) (x : E N) (hx : x ∉ Locality.strip δ Γ (ε/2)) :
    error δ U β h b u₁ u₂ =ᶠ[𝓝 x] 0 := by
  have he := away hf x hx
  filter_upwards [he,away hg x hx,he.iteratedFDeriv ℝ 2] with y hy hy' hl
  have hp : Lap u₁ y = Lap (0 : Field N) y := by
    simp only [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N) ℝ),hl]
  rw [error,Tphys,P,Lin,hp,hy,hy']
  simp [Lap,show (0 : Field N) = fun _ => 0 from rfl]

theorem global (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i)) (n : ℕ) :
    Spatial R₀ false δ n g₁ := by
  refine (of_paths H.geometry (fun y => piecewise H (hf.mono fun _ h => away h) ?_)).2
  intro j w hw
  let T := Here δ P₀ ε y j
  exact LiftJets.physical H (restrict hu T) (hf.filter_mono (below R₀ T)) hw j (by simp) n

theorem global_error (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i)) (n : ℕ) :
    let F := fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)
    (∀ᶠ i in R₀.l, Smooth δ.closed (F i)) ∧ Spatial R₀ true δ n F := by
  apply of_paths H.geometry
  intro y
  refine piecewise H ?_ ?_
  · exact (hf.and hg).mono fun i h => away_error h.1 h.2 U β (a₀ i)
  intro j w hw
  let T := Here δ P₀ ε y j
  have hd := below R₀ T
  have ha' : Cost (under R₀ T) false a₀ := RankOne.pull ha (tendsto_id.mono_left hd) (fun _ => rfl)
  exact panel_error H hs (restrict hu T) (restrict hv T) ha' (hf.filter_mono hd) (hg.filter_mono hd)
    (hr.filter_mono hd) hw j n

lemma obtain_lift (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (hu : Tame R₀ 𝓜 U₁) :
    ∃ g : ι → Field N, ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g i) := by
  choose! g hg using fun i (hi : Ready ν δ Γ U P₀ 𝓜 β ε (R₀.h i)) (hr : RealPacket 𝓜 (U₁ i)) =>
    PacketLift.raise hi hr
  exact ⟨g,((R₀.down.eventually H.ready).and hu.real).mono fun i h => hg i h.1 h.2⟩

end Corner.LiftError
