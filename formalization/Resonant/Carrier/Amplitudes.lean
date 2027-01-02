module
public import Resonant.Carrier.Three

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def weight (M : Cylinder) (x : ℝ) := (Nzero M x : ℂ)
def center (M : Cylinder) (x : ℝ) := 2 * weight M x
def leading (n : ℕ) (U : Line) (s : ℂ) (x : ℝ) := s * (phase (n*x) * phase (U x))
def side (M : Cylinder) (n : ℕ) (U : Line) (s : ℂ) (x : ℝ) :=
  weight M x * leading n U s x ^ 2

lemma nzero (hm : ModelSmooth M) : Circular (weight M) := by
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  exact ⟨Complex.ofRealCLM.contDiff.comp hd.nzero_smooth,hd.nzero_per.comp Complex.ofReal⟩

lemma leading_norm (n : ℕ) (U : Line) (hs : ‖s‖ = 1) (x : ℝ) :
    ‖leading n U s x‖ = 1 := by simp [leading,hs,Orbit.phase_norm]

lemma leading_tone (n : ℕ) (hs : ‖s‖ = 1) (hu : Tone 0 A (phase ∘ U)) :
    Tone (n:ℝ) (4*1*(4*1*A)) (leading n U s) := by
  have ht := (constant_tone s).mul ((harmonic n).mul hu)
  rw [add_zero,zero_add,hs] at ht
  exact ht

lemma family (hv : Calibrated v) (hm : ModelSmooth M) :
    ∃ C > 0, ∀ (n : ℕ) (s : ℂ) U r, ‖s‖ = 1 → Locked v M r U →
      Three M (2*n) C (center M) (side M n U s) := by
  obtain ⟨A,hA,ha⟩ := (nzero hm).tone
  obtain ⟨B,hB,hb⟩ := phase_bound hv M
  obtain ⟨D,hD,hd⟩ := ((nzero hm).scale 2).tone
  let R := 4*1*(4*1*B)
  let K := 4*A*(4*R*R)
  refine ⟨max D K,hD.trans_le (le_max_left ..),fun n s U r hs hu => ?_⟩
  have ht := leading_tone n hs (hb r U hu)
  have ht' := ha.mul (ht.mul ht)
  rw [zero_add,← two_mul] at ht'
  have hk : Tone (2*n) K (side M n U s) := by
    have hh : side M n U s = weight M * (leading n U s * leading n U s) := by
      funext x
      simp only [side,Pi.mul_apply,pow_two]
    rw [hh]
    exact ht'
  refine ⟨hd.mono (le_max_left ..),hk.mono (le_max_right ..),fun x => ?_,fun x => ?_⟩
  · rw [center,norm_mul,weight,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    norm_num
  · rw [side,norm_mul,weight,Complex.norm_real,Real.norm_eq_abs,norm_pow,leading_norm n U hs,
      one_pow,mul_one,sq_abs]

theorem three_waves (hv : Calibrated v) (hU : Response v 0 p U) (hV : Response v 4 q V)
    (M : Cylinder) (A B : ℝ) :
    ∃ D, ∀ {h b a₀ a₁}, Aligned v M h 4 b B → Three M b A a₀ a₁ →
      Approx v M h D (rhs v a₀ a₁) (total U V a₀ a₁) := by
  obtain ⟨D,hD⟩ := hU.approx hv M A B
  obtain ⟨E,hE⟩ := hV.approx hv M A B
  exact ⟨D+E+E,fun ha h => ((hD ha.zero h.base).add ha.pos.le
    (hE ha h.side)).add ha.pos.le (hE ha.neg h.side.star)⟩


end Corner.Carrier
