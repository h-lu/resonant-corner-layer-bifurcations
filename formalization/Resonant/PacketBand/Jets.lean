module
public import Resonant.PacketBand.Identity

@[expose] public noncomputable section
namespace Corner.PacketBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

section
variable {a : X₀ × E N → ℝ} {b : X₀ × E N}

lemma param_diff (ha : ContDiffAt ℝ ∞ a b) :
    ContDiffAt ℝ ∞ (fun z : X₀ × E N => fderiv ℝ (fun y => a (z.1,y)) z.2) b := by
  have ht : ContDiffAt ℝ ∞
      (Function.uncurry (fun z : X₀ × E N => fun y => a (z.1,y))) (b,b.2) :=
    ha.comp (f := fun z : (X₀ × E N) × E N => (z.1.1,z.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ht.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

lemma param_grad (hn : ContDiffAt ℝ ∞ d.normal b.2) (ha : ContDiffAt ℝ ∞ a b) :
    ContDiffAt ℝ ∞ (fun z : X₀ × E N => grad d (fun y => a (z.1,y)) z.2) b := by
  have hg : ContDiffAt ℝ ∞ (fun z : X₀ × E N => gradient (fun y => a (z.1,y)) z.2) b :=
    (InnerProductSpace.toDual ℝ (E N)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      b (param_diff ha)
  have ht := hn.comp (f := (Prod.snd : X₀ × E N → E N)) b contDiffAt_snd
  exact hg.sub ((ht.inner ℝ hg).smul ht)

lemma param_cov (hn : ContDiffAt ℝ ∞ d.normal b.2) (ha : ContDiffAt ℝ ∞ a b)
    (k : ℕ) {u : X₀ × E N → Fin k → E N} (hu : ContDiffAt ℝ ∞ u b) :
    ContDiffAt ℝ ∞ (fun z : X₀ × E N => cov d (fun y => a (z.1,y)) k z.2 (u z)) b := by
  induction k generalizing X₀ with
  | zero => exact ha
  | succ k ih =>
    have ht := hn.comp (f := (Prod.snd : X₀ × E N → E N)) b contDiffAt_snd
    have hp (i : Fin (k+1)) :
        ContDiffAt ℝ ∞ (fun z => project d z.2 (u z i)) b := by
      have hi := contDiffAt_pi.mp hu i
      exact hi.sub ((ht.inner ℝ hi).smul ht)
    let v (z : X₀ × E N) := fun i : Fin k => project d z.2 (u z i.succ)
    have hv : ContDiffAt ℝ ∞ v b := contDiffAt_pi.mpr fun i => hp i.succ
    have hq : ContDiffAt ℝ ∞ (Function.uncurry (fun z : X₀ × E N => fun x =>
        cov d (fun y => a (z.1,y)) k x (v z))) (b,b.2) := by
      let f : (X₀ × E N) × E N → X₀ × E N := fun w => (w.1.1,w.2)
      have ha' : ContDiffAt ℝ ∞ (a ∘ f) (b,b.2) :=
        ha.comp (f := f) (b,b.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      have hv' : ContDiffAt ℝ ∞ (v ∘ Prod.fst) ((b,b.2) : (X₀ × E N) × E N) :=
        hv.comp _ contDiffAt_fst
      exact ih (X₀ := X₀ × E N) (b := (b,b.2)) hn ha' hv'
    simp only [cov]
    exact (hq.fderiv (g := Prod.snd) contDiffAt_snd (m := ∞) (by simp)).clm_apply (hp 0)

end

end Corner.PacketBand
