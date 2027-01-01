module
public import Resonant.FibreAtlas.Range
public import Resonant.PacketLift.Glue
public import Resonant.PacketLift.Field
public import Resonant.PacketMass.Physical
public import Resonant.LiftJets.Physical

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.PacketLift.Glue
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

theorem axial_glue (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) (hv : ∀ j, Waveform (𝓜 j) h (V₁ j)) :
    ∃ f, Glued δ Γ P₀ 𝓜 h V₁ f := by
  have he (x : E N) : ∃ v : ℝ, (x ∉ band δ Γ δ.r₀ → v = 0) ∧
      ∀ j (p : Slot), |p.1| < δ.r₀ → x = tube δ (P₀ j) p → v = formula (𝓜 j) h (V₁ j) p := by
    by_cases hx : x ∈ band δ Γ δ.r₀
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (axial_split_domain A _ ▸ hx :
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
variable (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h) (hv : ∀ j, Waveform (𝓜 j) h (V₁ j))
  (hf : Glued δ Γ P₀ 𝓜 h V₁ ψ)
include H hv hf

lemma axial_vanishes {x : E N} (hx : x ∉ strip δ Γ (ε/2)) : ψ x = 0 := by
  by_cases hx' : x ∈ band δ Γ δ.r₀
  · rw [axial_split_domain H.toAxialAssembly] at hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    obtain ⟨p,hp,rfl⟩ := represent (H.sector j).toLayout _ hj
    have hs : Rlog h ≤ |(compress (𝓜 j) h p).1| := by
      by_contra! hs
      have ht := H.narrow (j := j) (p := p)
        (hs.le.trans (by linarith [(H.fits j).valid.log]))
      exact hx ⟨_,(H.sector j).contained ⟨p.2,rfl⟩,p.1,abs_le.mp ht.le,rfl⟩
    rw [hf.value _ p (abs_lt.mpr hp.1),formula,(hv j).off _ hs,zero_div]
  exact hf.off _ hx'

lemma axial_support : tsupport ψ ⊆ strip δ Γ (ε/2) :=
  closure_minimal (fun _ hx => by_contra fun he => hx (axial_vanishes H hv hf he))
    (strip_compact H.geometry H.label _).isClosed

lemma axial_smooth : ContDiff ℝ ∞ ψ := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ strip δ Γ (ε/2)
  · have ho := strip_sub (half_lt_self H.pos) hx
    rw [axial_split_domain H.toAxialAssembly] at ho
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    obtain ⟨p,hp,rfl⟩ := represent (H.sector j).toLayout _ hj
    have he := abs_lt.mpr hp.1
    apply through (H.sector j).smooth.contDiffAt ((H.widths j).reg he.le)
    refine ((hv j).regular (H.fits j) he.le).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.abs.continuousAt.eventually
      (gt_mem_nhds (he.trans H.lt))] with q hq
    exact hf.value j q hq
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (axial_support H hv hf he)))

lemma axial_transform : Transform δ Γ P₀ 𝓜 ε h ψ V₁ := by
  refine ⟨(axial_smooth H hv hf).continuous.continuousOn,?_,fun j => (hv j).off,?_⟩
  · intro x _ ho
    exact axial_vanishes H hv hf fun hx => ho (strip_sub (half_lt_self H.pos) hx)
  · intro j p hp
    rw [hf.value _ p (hp.trans H.lt),formula,mul_div_cancel₀ _ ((H.widths j).unit hp.le _).ne']
end Glued
end Corner.PacketLift

-- Fibre-weighted version of Resonant.PacketLift.Field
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

theorem axial_raise (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h) (hu : RealPacket 𝓜 u) :
    ∃ f, Raised δ Γ P₀ 𝓜 ε h u f := by
  have hv := fun j => waveform hu (H.fits j).valid
  obtain ⟨f,hf⟩ := axial_glue H.toAxialAssembly hv
  exact ⟨f,hu,hf,hf.axial_smooth H hv,hf.axial_support H hv,hf.axial_transform H hv⟩

lemma Raised.axial_interior (H : AxialRange ν δ Γ U P₀ 𝓜 β ε) (hf : Raised δ Γ P₀ 𝓜 ε h u ψ) :
    tsupport ψ ⊆ δ.Ω :=
  hf.support.trans (strip_domain H.geometry H.label ((half_lt_self H.pos).trans H.lt))

lemma Raised.axial_classical (H : AxialRange ν δ Γ U P₀ 𝓜 β ε) (hf : Raised δ Γ P₀ 𝓜 ε h u ψ) :
    ClassicalField δ ψ := by
  refine ⟨fun _ _ => hf.smooth.contDiffAt.of_le (by simp),fun x hx v _ => ?_⟩
  rw [H.geometry.isOpen.frontier_eq] at hx
  rw [fderiv_of_notMem_tsupport ℝ (fun he => hx.2 (hf.axial_interior H he))]
  rfl

theorem axial_cutoff_transform (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h)
    (hu : RealPacket 𝓜 u) (hf : CutoffLift δ Γ P₀ 𝓜 h u ψ) :
    Transform δ Γ P₀ 𝓜 ε h ψ (cut 𝓜 h u) := by
  obtain ⟨f,hg⟩ := axial_raise H hu
  have he := cutoff_unique hf hg.cutoff H.pieces
  refine ⟨fun x hx => (hf.1 _ hx).continuousAt.continuousWithinAt,?_,hg.transform.radial,?_⟩
  · intro x hx ho
    exact (he (subset_closure hx)).trans (hg.transform.off _ hx ho)
  · intro j p hp
    rw [he (subset_closure ((H.widths j).interior hp.le))]
    exact hg.transform.chart j p hp
end Corner.PacketLift

-- Fibre-weighted version of Resonant.PacketMass.Physical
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
variable {g₁ g₂ : ι → Field N}

theorem axial_weighted_error (H : PacketBounds.Control ν 𝓜 S)
    (A : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂)
    (hf : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₂ i) (g₂ i)) :
    Cost R₀ true (fun i => weighted δ β (density N) (R₀.h i) (g₁ i) (g₂ i) -
      packetPair (U₁ i) (U₂ i)) := by
  apply (mass_error H hu hv).congr
  filter_upwards [hu.real,hv.real,hf,hg,R₀.down.eventually A.ready] with i hi hj hk hl ha
  rw [Transform.axial_pairing A.toAxialAssembly A.lt ha.hp ha.fits
    (axial_cutoff_transform ha hi hk) (axial_cutoff_transform ha hj hl)]
end Corner.PacketMass

-- Fibre-weighted version of Resonant.LiftJets.Physical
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

theorem axial_physical (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (he : b₀ = true → Outer R₀ (scaled R₀ (𝓜 j) w₀)) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) b₀ n g₁ := by
  have hd := H.widths j
  have hc := cut_path (fun k => (H.sector k).model) hu he j n
  have hp := compression hd.frame (hw.mono fun _ hi => hi.1) n
  apply hd.descend hw
  refine ((JetPull.chain (F := fun i => compress (𝓜 j) (R₀.h i)) (a := w₀) hc hp).mul (inverse hd hw n)).congr ?_
  filter_upwards [hf,hw] with i hi hi'
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hi'.2)] with q hq
  rw [hi.transform.chart j q hq,mul_comm,← mul_assoc,inv_mul_cancel₀
    (hd.unit (le_of_lt hq) q.2.1).ne',one_mul]
  rfl
end Corner.LiftJets
