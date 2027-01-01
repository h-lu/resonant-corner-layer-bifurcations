module
public import Resonant.Elliptic.Directional
public import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-! Second weak derivatives on a smaller open set and their commutation. -/
@[expose] public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
open TauCeti.MeasureTheory
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}
variable {B : Opens (E N)} {e v : E N} {w z : W O}

abbrev Partial {O : Opens (E N)} (u d : W O) (v : E N) :=
  HasWeakLineDerivOn volume O (W1p.value u) (W1p.value d) v

def Twice {O : Opens (E N)} (u : W O) := ∀ e : E N, ∃ w : W O, Partial u w e

lemma Bounds.mono (h : Bounds O A V) (hs : B ≤ O) : Bounds B A V := by
  have h' : (B : Set (E N)) ⊆ O := hs
  obtain ⟨l,L,h₁⟩ := h.elliptic
  obtain ⟨C,h₂⟩ := h.bound
  obtain ⟨K,h₃⟩ := h.lip
  exact ⟨⟨l,L,h₁.mono_set h'⟩,h.meas.mono_measure (Measure.restrict_mono h' le_rfl),
    h.mass.mono_measure (Measure.restrict_mono h' le_rfl),⟨C,fun y hy => h₂ y (h' hy)⟩,
    ⟨K,h₃.mono h'⟩⟩

lemma Equation.mono (hu : Equation A V u) (hs : B ≤ O) :
    Equation A V (W1p.restrictL hs u) := by
  intro v
  rw [energyFormH1_restrictL,hu _]

lemma twice (h : Bounds O A V) (hu : Equation A V u)
    (hB : IsCompact (closure (B : Set (E N)))) (hs : closure (B : Set (E N)) ⊆ O) :
    Twice (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hs)) u) := by
  obtain ⟨l,L,h₁⟩ := h.elliptic
  obtain ⟨K,hK⟩ := h.lip
  have hzero (v : W₀ O) : energyFormH1 A 0 V u (v : W O) =
      ∫ x in (O : Set (E N)), (0 : Lp ℝ 2 (volume.restrict (O : Set (E N)))) x *
        W1p.value (v : W O) x := by
    rw [hu v]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (O : Set (E N)))] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  obtain ⟨U,hU⟩ := h₁.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    (fun _ _ => ⟨K,_,self_mem_nhdsWithin,hK⟩) (b := 0) MemLp.zero h.lp hzero hB hs
  intro e
  obtain ⟨w,hw⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 U e
  rw [Wkp.value_succ 1,Wkp.value_one,Wkp.value_one,hU] at hw
  exact ⟨w,hw⟩

lemma partial_value (hw : Partial u w e) :
    ⇑(W1p.value w) =ᵐ[volume.restrict (O : Set (E N))] fun x => ⟪W1p.gradient u x,e⟫ :=
  hw.ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn e)

lemma commute (hw : Partial u w e) (hz : Partial u z v) :
    (fun x => ⟪W1p.gradient w x,v⟫) =ᵐ[volume.restrict (O : Set (E N))]
      fun x => ⟪W1p.gradient z x,e⟫ :=
  (hw.comm ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn v) hz).ae_eq
    ((W1p.hasWeakFDerivOn z).hasWeakLineDerivOn e)

lemma precise_restrict (hs : B ≤ O) (u : W O) :
    EqOn (precise (W1p.restrictL hs u)) (precise u) B := by
  intro y hy
  exact preciseRepresentative_congr_ae_nhds (B.isOpen.mem_nhds hy) (W1p.value_restrictL_ae hs u)

lemma partial_precise {O : Opens (E N)} {u w : W O} {e : E N}
    (hg : LocHalf O (preciseGrad u)) (hw : Partial u w e) :
    EqOn (precise w) (fun x => ⟪gradient (precise u) x,e⟫) (O : Set (E N)) := by
  obtain ⟨h₁,h₂⟩ := precise_smooth hg
  have he : EqOn (precise w) (fun x => ⟪preciseGrad u x,e⟫) (O : Set (E N)) :=
    eqOn_preciseRepresentative_of_continuousOn O.isOpen
      (W1p.hasWeakFDerivOn w).locallyIntegrableOn
      ((partial_value hw).trans ((ae_grad u).fun_comp (⟪·,e⟫)))
      (hg.cont.inner continuousOn_const)
  exact fun x hx => (he hx).trans (by simp only [h₂ hx])

end Corner.Elliptic
