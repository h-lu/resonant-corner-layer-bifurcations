module
public import Resonant.Roam.Tangential

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


theorem no_cross (hs : SmoothCompactData S) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ u, Member d B M θ h u →
      ∀ y ∈ d.surface, u y ≠ d.p y := by
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose P hp A hm a hy ha using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨σ,hσ,d,H⟩ := flow hs hp
  have hs' : Tendsto σ U atTop := hσ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have hc : ∀ᶠ i in U, (a ∘ σ) i ∈ ((P ∘ σ) i).surface := Eventually.of_forall fun _ => hy _
  obtain ⟨y,hy',hb⟩ := H.surface hc
  have V : View U (P ∘ σ) d (a ∘ σ) (h ∘ σ) y := ⟨H,hc,hb,hy',ht.comp hs'⟩
  have hm' : ∀ᶠ i in U, Member ((P ∘ σ) i) B M θ ((h ∘ σ) i) ((A ∘ σ) i) :=
    Eventually.of_forall fun _ => hm _
  apply central V ho hm'
  apply tendsto_nhds_unique ((state_jets V hm').bdd.lim 0)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [field,sample,zoom,ha])

theorem recover_label (hs : SmoothCompactData S) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ u, Member d B M θ h u →
      ∃! D, Label d D ∧ ProfileSign d D u :=
  (no_cross hs B ho).mono fun _ hi _ hp _ hm =>
    single_label (hs.1 _ hp) hm.1.2.1 (hi _ hp _ hm)

end Corner.Roam
