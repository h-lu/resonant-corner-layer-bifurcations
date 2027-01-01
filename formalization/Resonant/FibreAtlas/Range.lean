module
public import Resonant.TubeChart.Axial
public import Resonant.ChartDomain.Width
public import Resonant.ChartDomain.Fit
public import Resonant.ChartMeasure.Pieces
public import Resonant.ChartMeasure.Mass
public import Resonant.PacketLift.Range

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ChartDomain.Width
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}

theorem axial_widths (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε > 0, ε < δ.r₀ ∧ ∀ j, Width δ (P₀ j) (𝓜 j) β ε := by
  obtain ⟨η,hη,hh⟩ := A.weight.2.2
  have he := eventually_all.mpr fun j => small (A.sector j).frame
  obtain ⟨ε,hε,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {t : ℝ | |t| < η ∧ ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x} ∈ 𝓝 (0:ℝ)
      from (continuous_abs.continuousAt.eventually (gt_mem_nhds
        (show |(0:ℝ)| < η by simpa using hη.1))).and he)
  have hb (t : ℝ) (ht : |t| ≤ ε) : |t| < η ∧ ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x :=
    hw (by simpa [Metric.mem_closedBall,Real.dist_eq] using ht)
  have hl := ((le_abs_self ε).trans_lt (hb ε (abs_of_pos hε).le).1).trans hη.2
  exact ⟨ε,hε,hl,fun j => ⟨(A.sector j).toLayout,A.geometry,hε,hl,fun t ht => (hb t ht).2 j,
    fun p hp => hh j _ _ _ (hb p.1 hp).1⟩⟩
end Corner.ChartDomain

-- Fibre-weighted version of Resonant.ChartDomain.Fit
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}

lemma axial_minscale (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) : ∃ a > 0, ∀ j x, 4*a < (𝓜 j).a x := by
  have aux (j) : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x, 4*a < (𝓜 j).a x := by
    have H := (A.sector j).frame
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Meridian.positive.le)
      H.sm.continuous.continuousOn
    have he : Tendsto (fun a : ℝ => 4*a) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const.mul continuous_id).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) (f := fun t : ℝ => 4*t)).tendsto
    filter_upwards [he.eventually (gt_mem_nhds (H.pos x))] with a ha y
    obtain ⟨z,hz,hy⟩ := H.per.exists_mem_Ico₀ Meridian.positive y
    rw [hy]
    exact lt_of_lt_of_le ha (hx (Ico_subset_Icc_self hz))
  exact ((eventually_mem_nhdsWithin.and (eventually_all.mpr aux))).exists
end Corner.ChartDomain

-- Fibre-weighted version of Resonant.ChartMeasure.Pieces
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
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
open Locality

lemma axial_split_domain (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) (ε : ℝ) :
    band δ Γ ε = ⋃ j, band δ (image (P₀ j)) ε := by
  ext x
  constructor
  · rintro ⟨y,hy,t,ht,rfl⟩
    rw [A.pieces.2.2] at hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j,_,hj,t,ht,rfl⟩
  · intro hx
    obtain ⟨j,y,hy,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact ⟨y,(A.sector j).contained hy,t,ht,rfl⟩

lemma axial_split (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀)
    (hg : ContinuousOn G δ.closed) (hz : ∀ x ∈ δ.Ω, x ∉ band δ Γ ε → G x = 0) :
    (∫ x in δ.Ω, G x) = ∑ j, ∫ x in band δ (image (P₀ j)) ε, G x := by
  have hδ := A.geometry
  have hi : band δ Γ ε ⊆ δ.Ω := (band_sub le_rfl).trans (strip_domain hδ A.label he)
  have hh : (∫ x in band δ Γ ε, G x ∂volume.restrict δ.Ω) = ∫ x in δ.Ω, G x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem hδ.isOpen.measurableSet] with x hx
    exact hz _ hx
  rw [Measure.restrict_restrict_of_subset hi] at hh
  rw [← hh,axial_split_domain A]
  obtain ⟨T⟩ := Outside.collar hδ
  apply integral_iUnion_fintype
  · exact fun j => (band_open hδ (A.sector j).label he).measurableSet
  · intro j k hj
    exact Corner.Tube.tube_disjoint T (A.sector j).surface (A.sector k).surface
      (fun _ h => (abs_lt.mpr h).trans (he.trans T.radius)) (A.pieces.2.1 hj)
  · intro j
    exact (hg.integrableOn_compact hδ.compact).mono_set
      (((band_sub le_rfl).trans (strip_domain hδ (A.sector j).label he)).trans subset_closure)

theorem axial_piecewise (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀)
    (hw : ∀ j, Width δ (P₀ j) (𝓜 j) β ε) (hh : 0 < h)
    (hg : ContinuousOn G δ.closed) (hz : ∀ x ∈ δ.Ω, x ∉ band δ Γ ε → G x = 0) :
    density N h * (∫ x in δ.Ω, G x) =
      ∑ j, raw ε (pull δ (P₀ j) (𝓜 j) G) / (period^2 * h) := by
  rw [axial_split A he hg hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => normalized (hw j) hh hg
end Corner.ChartMeasure

-- Fibre-weighted version of Resonant.ChartMeasure.Mass
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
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
namespace Transform

theorem axial_pairing (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀) (hh : 0 < h)
    (H : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁)
    (hv : Transform δ Γ P₀ 𝓜 ε h u₂ V₂) :
    weighted δ β (density N) h u₁ u₂ = mass V₁ V₂ := by
  have hb : ContinuousOn β δ.closed := fun x hx => (A.weight.1 _ hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (form β u₁ u₂) δ.closed :=
    (hu.cont.mul hv.cont).div (hb.pow _) fun _ hx => pow_ne_zero _ (A.weight.2.1 _ hx).ne'
  have hz : ∀ x ∈ δ.Ω, x ∉ Locality.band δ Γ ε → form β u₁ u₂ x = 0 := by
    intro x hx ho
    simp [form,hu.off x hx ho]
  have ht : weighted δ β (density N) h u₁ u₂ = density N h * ∫ x in δ.Ω, form β u₁ u₂ x := by
    rw [← integral_const_mul,weighted]
    exact integral_congr_ae (Eventually.of_forall fun _ => by unfold form; ring)
  rw [ht,axial_piecewise A he (fun j => (H j).toWidth) hh hg hz,mass]
  exact Finset.sum_congr rfl fun j _ => stretch hh (H j).frame (pull_product (H j) hu hv)
end Transform
end Corner.ChartMeasure

-- Fibre-weighted version of Resonant.PacketLift.Range
namespace Corner.PacketLift
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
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

structure AxialRange (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε : ℝ) : Prop
    extends AxialAssembly ν δ Γ U P₀ 𝓜 β where
  pos : 0 < ε
  lt : ε < δ.r₀
  widths : ∀ j, Width δ (P₀ j) (𝓜 j) β ε

structure AxialReady (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε h : ℝ) : Prop
    extends AxialRange ν δ Γ U P₀ 𝓜 β ε where
  hp : 0 < h
  fits : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h
  tight : ∀ j, Fit δ (P₀ j) (𝓜 j) β (ε/2) h

lemma axial_choose_width (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε, AxialRange ν δ Γ U P₀ 𝓜 β ε := by
  obtain ⟨ε,hε,hl,hw⟩ := axial_widths A
  exact ⟨ε,A,hε,hl,hw⟩

lemma AxialRange.half (A : AxialRange ν δ Γ U P₀ 𝓜 β ε) (j) :
    Width δ (P₀ j) (𝓜 j) β (ε/2) := by
  have hw := A.widths j
  have ht := half_lt_self A.pos
  exact ⟨hw.toLayout,hw.geom,half_pos A.pos,ht.trans A.lt,
    fun t h => hw.bounds t (h.trans ht.le),fun p h => hw.weights p (h.trans ht.le)⟩

lemma AxialRange.ready (A : AxialRange ν δ Γ U P₀ 𝓜 β ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), AxialReady ν δ Γ U P₀ 𝓜 β ε h := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr (fun j => (A.widths j).fit),
    eventually_all.mpr (fun j => (A.half j).fit)] with h hh h₁ h₂
  exact ⟨A,hh,h₁,h₂⟩

lemma AxialReady.narrow (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h)
    (hz : |(compress (𝓜 j) h p).1| ≤ 2 * Rlog h) : |p.1| < ε/2 := by
  have he := (H.tight j).inner _ hz
  rwa [expand_compact (H.tight j).valid] at he
end Corner.PacketLift
