module
public import Resonant.RankOne.Motion
public import Resonant.RankOne.Spectra
public import Resonant.Scalar.Accuracy

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

variable {Y e : ℝ}

def Accuracy (B : Base N) (U : Family N) (i : ℕ) (H₀ δ t e : ℝ) :=
  let p := params B U i H₀ δ t
  |ScalarModel.scale p - 1| ≤ e ∧ ∀ y : ℝ, y^2 = -minimumG B U i H₀ δ t →
    ScalarModel.Accurate (emb B) δ (mass B U i H₀ 0 / mass B U i H₀ t) e
      (p,y/spanY B U i H₀ δ t)

lemma normalized_root (hs : 0 < spanY B U i H₀ δ t)
    (hy : Y^2 = -minimumG B U i H₀ δ t) :
    (Y/spanY B U i H₀ δ t)^2 = -(ScalarModel.form (X B)).value (params B U i H₀ δ t) := by
  rw [div_pow,hy,minimumG,Morse.bottom,neg_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]

lemma Prepared.fading (hp : Prepared B U H J L A₀ c) :
    Cost (Corner.Germ.powers (regime hp.down)) true (fun i => curve B U H J i.1 i.2) :=
  hp.bounds.params_flat

lemma Prepared.accuracy (hp : Prepared B U H J L A₀ c) (D : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      Accuracy B U (J j) (H j) (H j^K) t (H j^D) := by
  have hδ : ∀ᶠ i in (Corner.Germ.powers (regime hp.down)).l, 0 < epsilon (regime hp.down) i :=
    Eventually.of_forall fun _ => Real.rpow_pos_of_pos (hp.down.1 _) _
  have ha := ScalarModel.root_accuracy (A := X B) (S := Corner.Germ.powers (regime hp.down))
    (p := fun i => curve B U H J i.1 i.2) (d := epsilon (regime hp.down)) (emb B) hp.fading hδ (epsilon_flat _)
    (k := fun i => central B U H J i.2 / track H J (mass B U) i.2)
    (base_cost hp.relative_mass) D
  filter_upwards [powers_iff.mp ha,hp.controlled] with K h hk
  filter_upwards [short_iff.mp h,short_iff.mp (Morse.Rates.s_pos hk)] with p hh hs
  filter_upwards [hh,hs] with j he ht t hi
  exact ⟨(he t hi).1,fun y hy => (he t hi).2 _ (normalized_root (B := B) (U := U) (i := J j) (H₀ := H j)
    (t := t) (δ := H j^K) (ht t hi) hy)⟩

lemma profile_at (hd : 0 < δ)
    (hv : ScalarModel.Valid (params B U i H₀ δ t,x/δ^5)) :
    profile B U i (timeH H₀ t) (δ^4) x =
      δ^4 • ScalarModel.W (params B U i H₀ δ t,x/δ^5) ∧
    ScalarModel.W (params B U i H₀ δ t,x/δ^5) =
      (x/δ^5) • ScalarModel.vec (params B U i H₀ δ t) +
        δ^3 • ScalarModel.Z (params B U i H₀ δ t,x/δ^5) :=
  ⟨(ScalarModel.answer_args (T := op B U i (timeH H₀ t))
    (v := vector B U i (timeH H₀ t)) (e := err B U (timeH H₀ t)) (x := x)
    (l := pair B (vector B U i (timeH H₀ t))) (b := level B U i (timeH H₀ t))
    (M := mass B U i H₀ t) hd.ne').symm,hv.wave⟩

end Corner.RankOne
