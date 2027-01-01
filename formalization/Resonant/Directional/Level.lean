module
public import Resonant.Directional.Converse
public import Resonant.RankOne.Completion

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


lemma isolated_level {e z : X B} {M : ℝ} {l : X B →L[ℝ] ℝ} {A : Operator B}
    (hd : 0 < δ) (hm : 0 < M)
    (ht : Margin B U h i r) (hv : LineAt h z b v (3*r/4))
    (hp : z = Crossing.potential B U h)
    (hA : A = right h z b v) (hM : M = moment v) (hl : l = pair B v)
    (hf : ClassicalField B.d φ) (hw : Realizes B φ (wave (δ^4) A v e x))
    (hs : ‖wave (δ^4) A v e x‖ ≤ r/8)
    (hz : ScalarModel.Valid (ScalarModel.args δ M b A v e l x))
    (hb : |M*δ^5*ScalarModel.branch (ScalarModel.args δ M b A v e l x)| < r/3) :
    OnlyLevel B.d h (lift U h φ) (r/3)
      (M*δ^5*ScalarModel.branch (ScalarModel.args δ M b A v e l x)) := by
  subst z A M l
  have hu : Realizes B (U h) ht.reg.spectrum.base := ht.reg.spectrum.base_eq
  have he := hv.level ht.reg.potential (e := e) (x := x)
    hd hm hz (lift_classical ht.reg.field hf) (hu.add (hw.smul _))
  exact (perturb (alone_of_margin ht) (lift_classical ht.reg.field hf)
    (hu.add (hw.smul _)) hs he hb).1

def matchWave (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ t x : ℝ) :=
  wave (δ^4) (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x = waveD B χ t x

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma branch (hd : 0 < δ) (hx : |x| ≤ H^T) (hm : matchWave B d U χ H δ t x)
    (hs : ‖waveD B χ t x‖ ≤ H^L/8)
    (hz : ScalarModel.Valid (parD B d U χ H δ t,x/δ^5))
    (hb : |spanD B χ δ t * ScalarModel.branch (parD B d U χ H δ t,x/δ^5)| < H^L/3) :
    OnlyLevel d (timeH H t) (lift U (timeH H t) (χ.w t x)) (H^L/3)
      (spanD B χ δ t * ScalarModel.branch (parD B d U χ H δ t,x/δ^5)) := by
  obtain ⟨i,hi,_⟩ := s.margin
  apply s.common.only.mpr
  have hM : massD B χ t = moment (B := s.physical) (vecD B χ t) := by
    unfold massD moment
    rw [show pair s.physical = pair B from pair_alter s.mean]
    rfl
  have hw : Realizes B (χ.w t x) (wave (δ^4) (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x) :=
    hm.symm ▸ s.wave_real hx
  refine isolated_level (B := s.physical) (e := errD B d U H t) (x := x)
    hd s.positive hi (s.isolation (v := vecD B χ t) s.vec_real) rfl s.op_eq hM
    (l := pair B (vecD B χ t)) ?_ (s.common.classical.mp (s.wave_classical hx)) hw ?_ hz hb
  · exact (DFunLike.congr_fun (pair_alter s.mean) (vecD B χ t)).symm
  · exact le_trans (congrArg norm (show wave _ _ _ _ _ = _ from hm)).le hs

lemma only (hd : 0 < δ)
    (hm : ∀ x, |x| ≤ H^T → matchWave B d U χ H δ t x)
    (hs : ∀ x, |x| ≤ H^T → ‖waveD B χ t x‖ ≤ H^L/8)
    (hz : ScalarModel.LineAt (parD B d U χ H δ t) (δ^5) (spanD B χ δ t) (H^T) (H^L) y) :
    let x := (ScalarModel.form (X B)).back (parD B d U χ H δ t) (δ^5) (spanD B χ δ t) y
    OnlyLevel d (timeH H t) (lift U (timeH H t) (χ.w t x)) (H^L/3)
      (ScalarModel.mu (parD B d U χ H δ t) (spanD B χ δ t) y) := by
  have he := ScalarModel.branch_eq_at (parD B d U χ H δ t) (spanD B χ δ t) y (pow_pos hd 5)
  dsimp only
  rw [he]
  have hx := hz.preimage.le
  exact s.branch hd hx (hm _ hx) (hs _ hx) (hz.valid (pow_pos hd _)) (by rw [← he]; exact hz.bound)

end Slice
end Corner.Directional
