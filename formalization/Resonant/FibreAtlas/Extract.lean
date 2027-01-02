module
public import Resonant.FibreAtlas.Error
public import Resonant.ExtractWave.Window
public import Resonant.ExtractWave.Chart
public import Resonant.ExtractWave.Residual
public import Resonant.ExtractWave.Formula
public import Resonant.ExtractWave.Estimate

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ExtractWave.Window
namespace Corner.ExtractWave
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
open PacketLift
variable {f₀ : Field N}

structure AxialWindow (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε a h : ℝ) : Prop
    extends AxialReady ν δ Γ U P₀ 𝓜 β ε h where
  ap : 0 < a
  low : ∀ j x, 4*a < (𝓜 j).a x
  small : a * h * Rlog h < ε

lemma axial_windows (A : AxialAssembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε, ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), AxialWindow ν δ Γ U P₀ 𝓜 β ε a h := by
  obtain ⟨ε,H⟩ := axial_choose_width A
  obtain ⟨a,ha,hl⟩ := axial_minscale A
  refine ⟨ε,a,ha,?_⟩
  filter_upwards [H.ready, (LogTail.shrink a).eventually (gt_mem_nhds H.pos)]
    with h hh ht using ⟨hh,ha,hl,ht⟩

lemma AxialWindow.small_coord (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h)
    (hf : Supported δ Γ a h f₀) (j : Fin l) (hp : |p.1| < ε)
    (hv : f₀ (tube δ (P₀ j) p) ≠ 0) : |p.1| ≤ a * h * Rlog h := by
  obtain ⟨T⟩ := Outside.collar H.geometry
  have he := T.inverse _ ((H.sector j).mem p.2.1 p.2.2) p.1 (hp.trans (H.lt.trans T.radius))
  have hb := (strip_coord T H.label (H.small.trans H.lt)
    (hf.2 (subset_tsupport _ hv))).2.2
  rwa [tube,he.1] at hb

lemma AxialWindow.inside (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h)
    (hf : Supported δ Γ a h f₀) (j : Fin l) (hp : |p.1| < ε)
    (hv : f₀ (tube δ (P₀ j) p) ≠ 0) :
    |(compress (𝓜 j) h p).1| ≤ Rlog h/2 := by
  have hd := (H.fits j).valid
  have hm : 2 * a ≤ (𝓜 j).a p.2.1 := by linarith [H.ap,H.low j p.2.1]
  change |p.1 / (h * (𝓜 j).a p.2.1)| ≤ _
  rw [abs_div,abs_of_pos (mul_pos H.hp (hd.pos _)),div_le_iff₀ (mul_pos H.hp (hd.pos _))]
  refine (H.small_coord hf j hp hv).trans ?_
  calc
    _ = Rlog h / 2 * (h * (2 * a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm H.hp.le)
      (half_pos hd.log).le
end Corner.ExtractWave

-- Fibre-weighted version of Resonant.ExtractWave.Chart
namespace Corner.ExtractWave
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
open PacketLift
variable {f₀ : Field N}

lemma AxialWindow.transform (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀) :
    Transform δ Γ P₀ 𝓜 ε h f₀ (profile δ P₀ 𝓜 h f₀) := by
  refine ⟨hf.1.continuous.continuousOn,?_,fun j _ hp => off (H.fits j).valid hp,?_⟩
  · exact fun _ _ hx => by
      by_contra he
      exact hx (strip_sub H.small (hf.2 (subset_tsupport _ he)))
  intro j p hp
  have hd := (H.fits j).valid
  rw [profile,compressed hd]
  by_cases hv : f₀ (tube δ (P₀ j) p) = 0
  · rw [hv,mul_zero,mul_zero]
  have hs : mask (𝓜 j) h (compress (𝓜 j) h p) = 1 := by
    apply ModelTail.gate_full (p := CylinderOp.pairOf (compress (𝓜 j) h p))
      (H.fits j).model hd.log (c := 2) (by norm_num)
    rw [inv_mul_eq_div]
    exact H.inside hf j hp hv
  rw [hs,one_mul]

lemma AxialWindow.thin (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (j : Fin l) : Azimuthal.Thin h (profile δ P₀ 𝓜 h f₀ j) := by
  intro p hp
  have hd := (H.fits j).valid
  by_cases ho : Rlog h ≤ |p.1|
  · exact off hd ho
  have hb : |p.1| ≤ 2*Rlog h := by linarith [hd.log]
  have hz : f₀ (place (𝓜 j) (tube δ (P₀ j)) h p) = 0 := by
    by_contra he
    have hh := H.inside hf j ((H.fits j).inner p hb) he
    rw [compact_expand hd] at hh
    exact hp.not_ge hh
  rw [Transform.scaled (H.fits j) (H.transform hf) hb,hz,mul_zero]
end Corner.ExtractWave

-- Fibre-weighted version of Resonant.ExtractWave.Residual
namespace Corner.ExtractWave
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
open PacketLift
variable {f₀ : Field N}
open CylinderOp

lemma AxialWindow.agrees (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (j : Fin l) (hp : |p.1| < Rlog h) :
    OrthogonalTube.cast (profile δ P₀ 𝓜 h f₀ j) =ᶠ[𝓝 p]
      wrap (𝓜 j) h (OrthogonalTube.cast (f₀ ∘ tube δ (P₀ j))) := by
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  have hc : central h (pairOf q) := hq
  rw [OrthogonalTube.cast,Transform.scaled (H.fits j) (H.transform hf) hc.band,Complex.ofReal_mul]
  rfl

theorem AxialWindow.full (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) (j : Fin l) (hp : |p.1| ≤ Rlog h / 2) :
    CylinderOp.full S (𝓜 j) h b (OrthogonalTube.cast (profile δ P₀ 𝓜 h f₀ j)) p =
      ↑(Strip.valU (𝓜 j) h (pairOf p) *
        correct δ U β (𝓜 j) (tube δ (P₀ j)) h b f₀ p) := by
  have hd := H.fits j
  have hc : central h (pairOf p) := hp.trans_lt (half_lt_self hd.valid.log)
  rw [Complex.ofReal_mul]
  exact identify hd.model hd.valid S hc (hd.metricScaled hd.valid hc.band) hf.1.contDiffAt
    (hd.weight hc.band) (H.agrees hf j hc) (Azimuthal.rapid_slice (wave hd hf.1) _) δ U b

lemma AxialWindow.zero (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) (j : Fin l) :
    Azimuthal.Thin h (residual S δ P₀ 𝓜 h b f₀ j) := by
  intro p hp
  rw [residual,Azimuthal.output,Azimuthal.full_off (H.fits j).valid (H.thin hf j) S b hp,
    Complex.zero_re]

lemma AxialWindow.response (H : AxialWindow ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) :
    ReverseWaves.Response S 𝓜 h b (profile δ P₀ 𝓜 h f₀) (residual S δ P₀ 𝓜 h b f₀) := by
  have hw (j) := wave (H.fits j) hf.1
  refine ⟨hw,fun j => Azimuthal.output_wave (H.fits j).valid (hw j) (H.thin hf j) S b,?_⟩
  intro j
  funext p
  change _ = Complex.ofReal ((CylinderOp.full S (𝓜 j) h b (OrthogonalTube.cast
    (profile δ P₀ 𝓜 h f₀ j)) p).re)
  rcases le_or_gt |p.1| (Rlog h / 2) with hp|hp
  · rw [H.full hf S b j hp,Complex.ofReal_re]
  · rw [Azimuthal.full_off (H.fits j).valid (H.thin hf j) S b hp,
      Complex.zero_re,Complex.ofReal_zero]
end Corner.ExtractWave

-- Fibre-weighted version of Resonant.ExtractWave.Formula
namespace Corner.ExtractWave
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
open PacketLift
variable {f₀ : Field N}
open CylinderOp
open Cluster LogMask
variable {B : Folds.Base N} {β₀ : Weight B} {ℓ : ι → ℝ} {Y₀ G₀ : ι → Field N}
    {x₁ : ι → E N}

theorem axial_formula (H : AxialWindow ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Supported B.d Γ a h f₀) (S : Meridian.Scale) (b : ℝ) (j : Fin l)
    (hp : |p.1| ≤ Rlog h / 2) :
    residual S B.d P₀ 𝓜 h b f₀ j p =
      let x := place (𝓜 j) (tube B.d (P₀ j)) h p
      Strip.valU (𝓜 j) h (pairOf p) * (β₀.field x * β₀.field x *
        (defect β₀ U h b f₀ x + miss B.d U (𝓜 j) (tube B.d (P₀ j)) h p * f₀ x)) := by
  have hx := (H.fits j).location (p := p) (by linarith [(H.fits j).valid.log])
  rw [residual,Azimuthal.output,H.full hf S b j hp,Complex.ofReal_re]
  dsimp only [OrthogonalTube.correct]
  rw [← defect_eq β₀ U H.hp b f₀ (subset_closure hx)]
  ring
end Corner.ExtractWave

-- Fibre-weighted version of Resonant.ExtractWave.Estimate
namespace Corner.ExtractWave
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
open PacketLift
variable {f₀ : Field N}
open CylinderOp
open Cluster LogMask
variable {B : Folds.Base N} {β₀ : Weight B} {ℓ : ι → ℝ} {Y₀ G₀ : ι → Field N}
    {x₁ : ι → E N}

theorem axial_along (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), AxialWindow ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) (S : Meridian.Scale) (j : Fin l) (hw : Inner R₀ w₀) :
    Cost R₀ true (fun i => residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i) j (w₀ i)) := by
  obtain ⟨h,H⟩ := ha.exists
  let X := fun i => place (𝓜 j) (tube B.d (P₀ j)) (R₀.h i) (w₀ i)
  have hi := R₀.down.eventually ha
  have hx : ∀ᶠ i in R₀.l, X i ∈ B.d.Ω := (hi.and hw.tube).mono fun _ h =>
    (h.1.fits j).location (p := w₀ _) h.2
  have hc : ∀ᶠ i in R₀.l, X i ∈ B.d.closed := hx.mono fun _ hi => subset_closure hi
  have hb := (JetPull.compact B.ok.compact β₀.smooth hc 0).val
  have hm := H.error j hw.tube
  have he := (defect_cost hf hx).add (hm.mul (field_cost hf hc))
  apply ((he.mul_left (hb.mul hb)).mul_left (multiplier (H.widths j) hw)).congr
  filter_upwards [hi,regular hf,hw] with i hi' hg hv
  exact axial_formula hi' hg S (ℓ i) j (abs_le.mpr hv.1)

theorem axial_small (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), AxialWindow ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) (S : Meridian.Scale) :
    Cost R₀ true (fun i => ChartMeasure.mass (residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i))
      (residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i))) := by
  refine ReverseWaves.mass_small (V₁ := fun i =>
    residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i)) ?_ (fun j _ hw => axial_along ha hf S j hw)
  intro j
  filter_upwards [R₀.down.eventually ha,regular hf] with i hi hg
  exact ⟨((hi.response hg S (ℓ i)).residual j).smooth.continuous,hi.zero hg S (ℓ i) j⟩
end Corner.ExtractWave
