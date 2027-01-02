module
public import Resonant.PacketLift.Synthesis

@[expose] public noncomputable section
namespace Corner.PacketLift
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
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
open ChartMeasure Locality
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}


structure Raised (δ : Data N) (Γ : Set (E N)) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder)
    (ε h : ℝ) (u : Packet l) (f : Field N) : Prop where
  real : RealPacket 𝓜 u
  glued : Glued δ Γ P₀ 𝓜 h (cut 𝓜 h u) f
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ strip δ Γ (ε/2)
  transform : Transform δ Γ P₀ 𝓜 ε h f (cut 𝓜 h u)

theorem raise (H : Ready ν δ Γ U P₀ 𝓜 β ε h) (hu : RealPacket 𝓜 u) :
    ∃ f, Raised δ Γ P₀ 𝓜 ε h u f := by
  have hv := fun j => waveform hu (H.fits j).valid
  obtain ⟨f,hf⟩ := glue H.toAssembly hv
  exact ⟨f,hu,hf,hf.smooth H hv,hf.support H hv,hf.transform H hv⟩

lemma Raised.cutoff (H : Raised δ Γ P₀ 𝓜 ε h u ψ) : CutoffLift δ Γ P₀ 𝓜 h u ψ :=
  ⟨fun _ _ => H.smooth.contDiffAt,fun x hx => H.glued.off x hx.2,
    fun j x φ t ht => H.glued.value j (t,x,φ) ht⟩

lemma Raised.interior (H : Range ν δ Γ U P₀ 𝓜 β ε) (hf : Raised δ Γ P₀ 𝓜 ε h u ψ) :
    tsupport ψ ⊆ δ.Ω :=
  hf.support.trans (strip_domain H.geometry H.label ((half_lt_self H.pos).trans H.lt))

lemma Raised.classical (H : Range ν δ Γ U P₀ 𝓜 β ε) (hf : Raised δ Γ P₀ 𝓜 ε h u ψ) :
    ClassicalField δ ψ := by
  refine ⟨fun _ _ => hf.smooth.contDiffAt.of_le (by simp),fun x hx v _ => ?_⟩
  rw [H.geometry.isOpen.frontier_eq] at hx
  rw [fderiv_of_notMem_tsupport ℝ (fun he => hx.2 (hf.interior H he))]
  rfl

lemma cutoff_unique (hf : CutoffLift δ Γ P₀ 𝓜 h u u₁) (hg : CutoffLift δ Γ P₀ 𝓜 h u u₂)
    (hp : Pieces δ Γ P₀) : Same δ u₁ u₂ := by
  intro x hx
  by_cases ht : x ∈ band δ Γ δ.r₀
  · obtain ⟨y,hy,t,ht,rfl⟩ := ht
    rw [hp.2.2] at hy
    obtain ⟨j,⟨s,φ⟩,rfl⟩ := mem_iUnion.mp hy
    exact (hf.2.2 j s φ t (abs_lt.mpr ht)).trans (hg.2.2 j s φ t (abs_lt.mpr ht)).symm
  exact (hf.2.1 ⟨hx,ht⟩).trans (hg.2.1 ⟨hx,ht⟩).symm

theorem cutoff_transform (H : Ready ν δ Γ U P₀ 𝓜 β ε h)
    (hu : RealPacket 𝓜 u) (hf : CutoffLift δ Γ P₀ 𝓜 h u ψ) :
    Transform δ Γ P₀ 𝓜 ε h ψ (cut 𝓜 h u) := by
  obtain ⟨f,hg⟩ := raise H hu
  have he := cutoff_unique hf hg.cutoff H.pieces
  refine ⟨fun x hx => (hf.1 _ hx).continuousAt.continuousWithinAt,?_,hg.transform.radial,?_⟩
  · intro x hx ho
    exact (he (subset_closure hx)).trans (hg.transform.off _ hx ho)
  · intro j p hp
    rw [he (subset_closure ((H.widths j).interior hp.le))]
    exact hg.transform.chart j p hp


end Corner.PacketLift
