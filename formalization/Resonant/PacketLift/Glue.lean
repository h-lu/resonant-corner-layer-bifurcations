module
public import Resonant.PacketLift.Formula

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


structure Glued (δ : Data N) (Γ : Set (E N)) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder)
    (h : ℝ) (V : Fin l → Slot → ℝ) (f : Field N) : Prop where
  off : ∀ x, x ∉ band δ Γ δ.r₀ → f x = 0
  value : ∀ j (p : Slot), |p.1| < δ.r₀ → f (tube δ (P₀ j) p) = formula (𝓜 j) h (V j) p

theorem glue (A : Assembly ν δ Γ U P₀ 𝓜 β) (hv : ∀ j, Waveform (𝓜 j) h (V₁ j)) :
    ∃ f, Glued δ Γ P₀ 𝓜 h V₁ f := by
  have he (x : E N) : ∃ v : ℝ, (x ∉ band δ Γ δ.r₀ → v = 0) ∧
      ∀ j (p : Slot), |p.1| < δ.r₀ → x = tube δ (P₀ j) p → v = formula (𝓜 j) h (V₁ j) p := by
    by_cases hx : x ∈ band δ Γ δ.r₀
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (split_domain A _ ▸ hx :
        x ∈ ⋃ j, band δ (image (P₀ j)) δ.r₀)
      obtain ⟨p,hp,rfl⟩ := represent (A.sector j).toLayout _ hj
      refine ⟨formula (𝓜 j) h (V₁ j) p,fun ho => (ho hx).elim,?_⟩
      rintro k ⟨t,y,θ⟩ ht hh
      obtain ⟨rfl,hs,hy⟩ := A.unique (abs_lt.mpr hp.1) ht hh
      change p.1 = t at hs
      subst t
      exact (hv j).agrees (A.sector j).toLayout hy _
    · refine ⟨0,fun _ => rfl,?_⟩
      intro j p hp he
      exact (hx ⟨_,(A.sector j).contained ⟨p.2,rfl⟩,p.1,abs_lt.mp hp,he⟩).elim
  choose f h₀ h₁ using he
  exact ⟨f,h₀,fun j p hp => h₁ _ j p hp rfl⟩

namespace Glued
variable (H : Ready ν δ Γ U P₀ 𝓜 β ε h) (hv : ∀ j, Waveform (𝓜 j) h (V₁ j))
  (hf : Glued δ Γ P₀ 𝓜 h V₁ ψ)
include H hv hf

lemma vanishes {x : E N} (hx : x ∉ strip δ Γ (ε/2)) : ψ x = 0 := by
  by_cases hx' : x ∈ band δ Γ δ.r₀
  · rw [split_domain H.toAssembly] at hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    obtain ⟨p,hp,rfl⟩ := represent (H.sector j).toLayout _ hj
    have hs : Rlog h ≤ |(compress (𝓜 j) h p).1| := by
      by_contra! hs
      have ht := H.narrow (j := j) (p := p)
        (hs.le.trans (by linarith [(H.fits j).valid.log]))
      exact hx ⟨_,(H.sector j).contained ⟨p.2,rfl⟩,p.1,abs_le.mp ht.le,rfl⟩
    rw [hf.value _ p (abs_lt.mpr hp.1),formula,(hv j).off _ hs,zero_div]
  exact hf.off _ hx'

lemma support : tsupport ψ ⊆ strip δ Γ (ε/2) :=
  closure_minimal (fun _ hx => by_contra fun he => hx (vanishes H hv hf he))
    (strip_compact H.geometry H.label _).isClosed

lemma smooth : ContDiff ℝ ∞ ψ := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ strip δ Γ (ε/2)
  · have ho := strip_sub (half_lt_self H.pos) hx
    rw [split_domain H.toAssembly] at ho
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    obtain ⟨p,hp,rfl⟩ := represent (H.sector j).toLayout _ hj
    have he := abs_lt.mpr hp.1
    apply through (H.sector j).smooth.contDiffAt ((H.widths j).reg he.le)
    refine ((hv j).regular (H.fits j) he.le).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.abs.continuousAt.eventually
      (gt_mem_nhds (he.trans H.lt))] with q hq
    exact hf.value j q hq
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (support H hv hf he)))

lemma transform : Transform δ Γ P₀ 𝓜 ε h ψ V₁ := by
  refine ⟨(smooth H hv hf).continuous.continuousOn,?_,fun j => (hv j).off,?_⟩
  · intro x _ ho
    exact vanishes H hv hf fun hx => ho (strip_sub (half_lt_self H.pos) hx)
  · intro j p hp
    rw [hf.value _ p (hp.trans H.lt),formula,mul_div_cancel₀ _ ((H.widths j).unit hp.le _).ne']

end Glued


end Corner.PacketLift
