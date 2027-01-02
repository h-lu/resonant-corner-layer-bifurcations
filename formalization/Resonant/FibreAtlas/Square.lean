module
public import Resonant.FibreAtlas.Global
public import Resonant.FibreMultiplier.Packets
public import Resonant.ChartMeasure.Product
public import Resonant.PacketMass.Trim
public import Resonant.SquareLift.Subtract
public import Resonant.SquareLift.Difference

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.ChartMeasure.Product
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

def axial_square (𝓜 : Fin l → Cylinder) (h : ℝ) (V : Fin l → Slot → ℝ) (j : Fin l) (p : Slot) :=
  FibreMultiplier.value (𝓜 j) h p.1 p.2.1 * (V j p)^2

lemma axial_mult_core (hm : ModelSmooth M) (hd : Strip.Valid M h) (hp : |p.1| < Rlog h) :
    FibreMultiplier.value M h p.1 p.2.1 =
      FibreMultiplier.coeff M (CylinderOp.scalePoint M h p).1 p.2.1 * (M.b (CylinderOp.scalePoint M h p).1 p.2.1 ^ 2 /
      M.U (CylinderOp.scalePoint M h p).1 p.2.1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hm
  have hs : switch M h p.1 = 1 := by
    apply (he _).2.2
    rw [abs_div,abs_of_pos hd.log,div_le_iff₀ hd.log,one_mul]
    exact hp.le
  simp [FibreMultiplier.value,hs,CylinderOp.scalePoint,CylinderOp.pairOf,Strip.radius]
namespace Transform

lemma axial_multiply (hτ : tau (tube δ (P₀ j) p) = FibreMultiplier.altitude (𝓜 j) p.1 p.2.1)
    (H : Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁)
    (hp : |p.1| < ε) :
    axial_square 𝓜 h V₁ j (compress (𝓜 j) h p) =
      (𝓜 j).U p.1 p.2.1 * (FibreGauge.Warp.g (tau (tube δ (P₀ j) p)) * (β (tube δ (P₀ j) p)^2 * (u₁ (tube δ (P₀ j) p))^2)) := by
  have ha := H.unit hp.le p.2.1
  unfold axial_square
  by_cases ht : |(compress (𝓜 j) h p).1| < Rlog h
  · rw [axial_mult_core H.model H.valid ht,expand_compact H.valid,hu.chart _ _ hp,H.weights _ hp.le]
    simp only [compress,FibreMultiplier.coeff,hτ]
    field_simp
  · have he := hu.chart j p hp
    rw [hu.radial _ _ (le_of_not_gt ht)] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_left ha.ne'
    simp [hu.radial _ _ (le_of_not_gt ht),hz]
end Transform
end Corner.ChartMeasure

-- Fibre-weighted version of Resonant.PacketMass.Trim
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
open ModelTail

lemma axial_squared (hu : RealPacket 𝓜 u) (h : ℝ) :
    ChartMeasure.axial_square 𝓜 h (cut 𝓜 h u) =
      values (trimmed 𝓜 h (trimmed 𝓜 h (axial_packetSquare 𝓜 h u))) := by
  rw [← trim_eq]
  funext j p
  rw [ChartMeasure.axial_square,cut,cut,← congrFun (congrFun (trim_eq (axial_packetSquare 𝓜 h u) 𝓜 h) j) p,
    cut,values,values,Packets.axial_evaluate_square hu]
  ring
end Corner.PacketMass

-- Fibre-weighted version of Resonant.SquareLift.Subtract
namespace Corner.SquareLift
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
open LiftError
variable {W₂ : ι → Packet l} {g₃ : ι → Field N}

def axial_difference (β f g : Field N) : Field N := fun x =>
  g x - FibreGauge.Warp.g (tau x) * (β x ^ 2 * (f x)^2)

lemma axial_formula (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁)
    (hg : Raised δ Γ P₀ 𝓜 ε h (axial_packetSquare 𝓜 h u) u₂) (j : Fin l) (hp : |p.1| < ε) :
    axial_difference β u₁ u₂ (tube δ (P₀ j) p) =
      values (remainder 𝓜 h (axial_packetSquare 𝓜 h u)) j (compress (𝓜 j) h p) *
        ((𝓜 j).U p.1 p.2.1)⁻¹ := by
  have hd := fun k => (H.fits k).valid
  have hv := PacketMass.real hd hg.real
  have hc := hf.transform.axial_multiply ((H.sector j).height _ _ _) (H.fits j) hp
  rw [PacketMass.axial_squared hf.real] at hc
  rw [remainder,sub_values hv (PacketMass.real hd hv),hc,← trim_eq,hg.transform.chart _ _ hp,
    axial_difference,← mul_sub,mul_comm _ ((𝓜 j).U p.1 p.2.1)⁻¹,← mul_assoc ((𝓜 j).U p.1 p.2.1)⁻¹,
    inv_mul_cancel₀ ((H.fits j).unit hp.le p.2.1).ne',one_mul]
end Corner.SquareLift

-- Fibre-weighted version of Resonant.SquareLift.Difference
namespace Corner.SquareLift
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
open LiftError
variable {W₂ : ι → Packet l} {g₃ : ι → Field N}

def axial_squares (R : Regime ι) (𝓜 : Fin l → Cylinder) (U₁ : ι → Packet l) :=
  fun i => axial_packetSquare 𝓜 (R.h i) (U₁ i)

lemma axial_chart (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (hv : Tame R₀ 𝓜 (axial_squares R₀ 𝓜 U₁))
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (axial_squares R₀ 𝓜 U₁ i) (g₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true n
      (fun i => axial_difference β (g₁ i) (g₂ i)) := by
  have hd := H.widths j
  have hr := tail (fun k => (H.sector k).model) hv j (scaled R₀ (𝓜 j) w₀) n
  have hp := compression hd.frame (hw.mono fun _ h => h.1) n
  apply hd.descend hw
  refine ((JetPull.chain (F := fun i => compress (𝓜 j) (R₀.h i)) (a := w₀) hr hp).mul
    (LiftJets.inverse hd hw n)).congr ?_
  filter_upwards [R₀.down.eventually H.ready,hf,hg,hw] with i hi h₁ h₂ h₃
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h₃.2)] with q hq
  exact axial_formula hi h₁ h₂ j hq

theorem axial_spatial (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (hv : Tame R₀ 𝓜 (axial_squares R₀ 𝓜 U₁))
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (axial_squares R₀ 𝓜 U₁ i) (g₂ i))
    (n : ℕ) : Spatial R₀ true δ n (fun i => axial_difference β (g₁ i) (g₂ i)) := by
  refine (of_paths H.geometry (fun y => axial_piecewise H ?_ ?_)).2
  · filter_upwards [hf,hg] with i hi hj x hx
    filter_upwards [away hi x hx,away hj x hx] with z hz hz'
    simp [axial_difference,hz,hz']
  · intro j w hw
    let T := Here δ P₀ ε y j
    exact axial_chart H (LiftError.restrict hv T) (hf.filter_mono (below R₀ T))
      (hg.filter_mono (below R₀ T)) hw j n
end Corner.SquareLift
