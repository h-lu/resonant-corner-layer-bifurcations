module
public import Resonant.ShellInvariant.Helm

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

lemma helm_eq {Y Z : E N → Line} (he : Germ K (principal γ Y) Z)
    (hx : x ∈ K) (s : ℝ) : (γ x)^2 * helm (Y x) s = Z x s :=
  congrFun (he x hx).eq_of_nhds s

lemma outer_fixed (hd : Geometry ((shell N).mean p)) (hw : B.Out W)
    (hp : Fixed g univ p) (i : ℕ) : Fixed g (core ((shell N).mean p)) (W i) := by
  let d := (shell N).mean p
  have ho : IsOpen (core d) := core_open hd
  have hg : MapsTo g (core d) (core d) := core_map p g
  have hm : Fixed g (core d) d.m := (mass_fixed hp).mono (subset_univ _)
  have hr : Fixed g (core d) (rate d) := (rate_fixed p g).mono (subset_univ _)
  have hρ : Fixed g (core d) (phase d B.η) := (phase_fixed hd B g).mono (subset_univ _)
  have hφ : Phase d (rate d) (phase d B.η) (RefBuild.defect d B.η) := B.phase_ok hd
  have hs : Smooth (core d) (phase d B.η) := fun _ hx => hφ.scale _ (core_off d hx)
  have hw' : ∀ i, Reg (core d) (W i) :=
    fun i _ hx => (hw.packet i).reg _ (core_off d hx)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro x hx
    cases i with
    | zero =>
      ext s
      rw [hw.first,wave,wave,amplitude_fixed hd B hp x (mem_univ _)]
    | succ j =>
      have hk := core_off d hx
      have hy := core_off d (hg hx)
      refine helm_unique ((hw.packet _).modes hy).self_of_nhds
        ((hw.packet _).modes hk).self_of_nhds ?_ ?_
      · have he := outer_rhs ho hg hm hs hρ (defect_fixed hd B g) (j := j)
          (fun i _ => hw' i) (fun i hi => ih i (Nat.lt_succ_of_le hi))
        ext s
        apply mul_left_cancel₀ (pow_ne_zero 2 (hφ.mass.2 _ hk).ne')
        have h1 := helm_eq (hw.step j) hy s
        have h2 := helm_eq (hw.step j) hk s
        rw [hr x hx,he x hx] at h1
        exact h1.trans h2.symm
      · rw [hw.neumann j _ hy,hw.neumann j _ hk]
        exact ((ih j (Nat.lt_succ_self _)).at_time 0).flux ho hr hρ x hx

end Corner.ShellInvariant
