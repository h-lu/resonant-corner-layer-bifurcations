module
public import Resonant.PulseSheet.Result

@[expose] public noncomputable section
namespace Corner.PulseCover
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}
open PulseSheet
variable {φ ψ g : Field N} {w : X B} {D : Set (E N)} {m : ℝ} {M : ℕ}

lemma recover (s : Ready B (B.d.mean φ) U χ H L T δ β c t)
    (hf : Solves (B.d.mean φ) (timeH H t) g)
    (hr : Realizes B (diff U (timeH H t) g) w) :
    let v := vecD B χ t
    let z := pair B v w
    pair B v v = 1 ∧
    FixedGraph (opD B (B.d.mean φ) U χ H t) v (errD B (B.d.mean φ) U H t) z w ∧
    scalar (χ.b t) v (errD B (B.d.mean φ) U H t) w z = 0 := by
  have hs := s.slice
  have hv : Realizes hs.physical (χ.ψ t) (vecD B χ t) := hs.vec_real
  have hm := hs.isolation hv
  have h := hm.back hs.regular.potential
    ((compatible (A := hs.regular.spectrum) hs.err_real
      (diff_classical hf hs.regular.field) hr).mp (diff_solves hf))
  have hu := hm.unit
  have he : pair hs.physical = pair B := pair_alter hs.mean
  unfold scalar at h
  rw [he] at h hu
  dsimp only
  rw [hs.op_eq]
  exact ⟨hu,h⟩

lemma unique_wave (s : Ready B d U χ H L T δ β c t) (hx : |x| ≤ H^T)
    (he : FixedGraph (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x w)
    (hw : ‖(δ^4)⁻¹ • w‖ < c) : waveD B χ t x = w := by
  have ho := (s.check _ hx).op
  have ha : ScalarModel.data (parD B d U χ H δ t,x/δ^5) =
      Quadratic.input (δ^4) (opD B d U χ H t)
        (drive (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x) :=
    ScalarModel.data_args (M := massD B χ t) (b := χ.b t) (l := pair B (vecD B χ t)) s.pos.ne'
  rw [ha] at ho
  exact (s.same hx).symm.trans (s.unique _ (pow_ne_zero _ s.pos.ne') _ ho _ hw _ he)



def Radius (B : Base N) (H δ T m c : ℝ) :=
  ∀ v w : X B, pair B v v = 1 → ‖w‖ ≤ H^m →
    |pair B v w| < H^T ∧ ‖(δ^4)⁻¹ • w‖ < c

lemma radius (R : Regime ι) (B : Base N)
    (hc : 0 < c) (ht : T < m) (hk : K*4 < m) :
    ∀ᶠ i in R.l, Radius B (R.h i) (R.h i ^ K) T m c := by
  filter_upwards [captures R B ht,shrink_bound R hk 1 hc,R.pos] with i hi hj h v w hv hw
  refine ⟨hi v w hv hw,?_⟩
  have hp := Real.rpow_pos_of_pos h (K*4)
  rw [← Real.rpow_mul_natCast h.le, Nat.cast_ofNat,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_eq_div,div_lt_iff₀ hp]
  rw [one_mul] at hj
  exact hw.trans_lt hj

lemma backward (s : Ready B (B.d.mean φ) U σ.toRealChart H L T δ β c t)
    (hR : Radius B H δ T m c) (hf : Solves (B.d.mean φ) (timeH H t) g)
    (hr : ∀ z ∈ B.d.closed, |diff U (timeH H t) g z| < H^m) :
    ∃ y, y^2 = -σ.m t ∧ Same (B.d.mean φ) g ((canonical B (B.d.mean φ) U σ H δ).u t y) := by
  let w := res s.slice.physical (classical_cont (diff_classical (B := s.slice.physical) hf s.slice.regular.field))
  have hw : Realizes B (diff U (timeH H t) g) w := fun _ => rfl
  let x := pair B (vecD B σ.toRealChart t) w
  obtain ⟨hv,he,hg⟩ := recover s hf hw
  obtain ⟨hx,hn⟩ := hR _ w hv (hw.norm_lt hr).le
  have hu := unique_wave s hx.le he hn
  have hz : σ.G t x = 0 := by
    rw [(s.slice.fixed hx.le).2,hu]
    exact hg
  refine ⟨σ.Y t x,?_,?_⟩
  · have h := (s.slice.graph hx.le).2.2.2.2.2.2.2.2.2.1
    rw [hz,mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  · rw [exact_graph s hx.le]
    have hv' : Realizes B (σ.w t x) w := hu ▸ s.slice.wave_real hx.le
    have h := lift_same (hw.eq hv') U (timeH H t)
    rw [lift_diff U hf.1] at h
    exact h


end Corner.PulseCover
