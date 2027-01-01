module
public import Resonant.Shore.Agreement

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


open NormalODE
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {B : Set (X × ℝ)} {F : X × ℝ → Line} {x : X}

lemma avg_jets (hu : Reg B F) (hb : IsOpen B) (ho : IsOpen O)
    (hm : O ×ˢ unitI ⊆ B) (hx : x ∈ O) (s : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => avg F y s) x =
      ∫ t : unitI, iteratedFDeriv ℝ k (fun y => F (y,t) s) x := by
  let : IsFiniteMeasure (volume : Measure unitI) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp unit_integrable
  have hf : ContDiffOn ℝ ∞ (fun z => F z s) B :=
    fun _ hz => (hu.at_s hz s).contDiffWithinAt
  simp only [avg,one_smul]
  apply TauCeti.iteratedFDeriv_integral_of_continuous_jets
    (f := fun t : unitI => fun y => F (y,t) s) ho _ _ k hx
  · intro t
    exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => hm ⟨hy,t.2⟩)
  intro j
  exact (hf.continuousOn_iteratedFDeriv_partial hb (k := j) (by simp)).comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn
    (fun z hz => hm ⟨hz.2,z.1.2⟩)

lemma peel_jets (hu : Reg B F) (hb : IsOpen B) (hst : radialStar B)
    {z : X × ℝ} (hz : z ∈ B) (s : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => peel F y s) z =
    ∫ t : unitI, iteratedFDeriv ℝ k (fun y => pd F (0,1) (compress (y,t)) s) z := by
  have ho := hb.preimage (show Continuous (compress (X := X)) from
    continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  exact avg_jets (pull_reg (hu.dir (0,1))
    (fun _ _ => contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd))
    (mapsTo_preimage _ _)) ho hb hst hz s k

lemma peel_reg (hu : Reg B F) (hb : IsOpen B) (hst : radialStar B) :
    Reg B (peel F) := by
  have ho := hb.preimage (show Continuous (compress (X := X)) from
    continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  exact avg_reg (pull_reg (hu.dir (0,1))
    (fun _ _ => contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd))
    (mapsTo_preimage _ _)) ho hb hst

lemma Identical.peeled {G : X × ℝ → Line} {s : ℝ}
    (he : Identical (x,0) (fun y => F y s) (fun y => G y s))
    (hu : Reg B F) (hv : Reg B G) (hb : IsOpen B) (hst : radialStar B)
    (hx : (x,(0:ℝ)) ∈ B) :
    Identical (x,0) (fun y => peel F y s) (fun y => peel G y s) := by
  have h₁ := (peel_reg hu hb hst).at_s hx s
  have h₂ := (peel_reg hv hb hst).at_s hx s
  refine fun _ => ⟨h₂,.of_forall fun _ => h₁,fun j _ => ?_⟩
  have hh : Identical (x,0) (fun z => pd F (0,1) z s) (fun z => pd G (0,1) z s) :=
    he.diff.post (ContinuousLinearMap.apply ℝ ℝ ((0:X),(1:ℝ))).contDiff.contDiffAt
  have heq : iteratedFDeriv ℝ j (fun y => peel F y s) (x,0) =
      iteratedFDeriv ℝ j (fun y => peel G y s) (x,0) := by
    rw [peel_jets hu hb hst hx,peel_jets hv hb hst hx]
    refine integral_congr_ae (.of_forall fun t => ?_)
    let A (z : X × ℝ) := compress (z,t.val)
    have ha : Identical (x,0) A A :=
      .refl (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))
    apply Identical.order _ j
    refine Identical.comp (H := fun z => pd F (0,1) z s) (J := fun z => pd G (0,1) z s) ?_ ha
    simp only [compress,mul_zero]
    exact hh
  rw [← heq]
  exact tendsto_const_nhds
end


end Corner.Shore
