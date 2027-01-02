module
public import Resonant.ShellPerturb.Distance

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}


lemma extend {P : ℕ → ℝ → Prop}
    (h₀ : ∀ᶠ i in atTop, 0 < H₀ i ∧ H₀ (i+1) < H₀ i)
    (ht : Tendsto H₀ atTop (𝓝 0)) (he : ∀ᶠ i in atTop, P i (H₀ i)) :
    ∃ H, Down H ∧ StrictAnti H ∧ ∀ᶠ i in atTop, P i (H i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h₀
  let H := fun i => if i < n then H₀ n + (n:ℝ) - i else H₀ i
  have hpos (i) : 0 < H i := by
    dsimp [H]
    split
    · rename_i hi
      have : (i:ℝ) < n := by exact_mod_cast hi
      linarith [(hn n le_rfl).1]
    · rename_i hi
      exact (hn i (le_of_not_gt hi)).1
  have hdec : StrictAnti H := by
    apply strictAnti_nat_of_succ_lt
    intro i
    by_cases hi : i < n
    · rw [show H i = _ from ite_eq_left hi]
      by_cases hj : i+1 < n
      · simp only [H,ite_eq_left hj,Nat.cast_add,Nat.cast_one]
        linarith
      have ht' : i+1 = n := by omega
      rw [ht',show H n = H₀ n from ite_eq_right (lt_irrefl n)]
      linarith [show (i:ℝ) < n by exact_mod_cast hi]
    have hj : ¬ i+1 < n := by omega
    simp only [H,ite_eq_right hi,ite_eq_right hj]
    exact (hn i (le_of_not_gt hi)).2
  have hv : H =ᶠ[atTop] H₀ :=
    (eventually_ge_atTop n).mono fun _ hi => ite_eq_right (not_lt.mpr hi)
  refine ⟨H,⟨hpos,hdec.antitone,ht.congr' hv.symm⟩,hdec,?_⟩
  filter_upwards [hv,he] with i hi hp
  rwa [hi]

lemma sequence {P : ℕ → ℝ → Prop} (hN : 2 ≤ N) (ha : 0 < a) (hM : 0 < M)
    (he : ∀ᶠ l in atTop, ∃ h ∈ Icc (endpt a M N l) (endpt a (-M) N l), P l h) :
    ∃ H, Down H ∧ StrictAnti H ∧ ∀ᶠ l in atTop,
      |H l-Real.sqrt a/Real.sqrt (AngularEnergy N l)| ≤ M*(2*Real.sqrt a)/(l:ℝ)^3 ∧ P l (H l) := by
  let Q := fun l h => h ∈ Icc (endpt a M N l) (endpt a (-M) N l) ∧ P l h
  let H : ℕ → ℝ := fun l => if e : ∃ h, Q l h then e.choose else 0
  have hh : ∀ᶠ l in atTop, Q l (H l) := by
    filter_upwards [he] with l hl
    have hv : ∃ h, Q l h := hl
    rw [show H l = hv.choose from dite_eq_left hv]
    exact hv.choose_spec
  have hpos : ∀ᶠ l in atTop, 0 < H l ∧ H (l+1) < H l := by
    filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh,
      consecutive hN ha M,(endpt_down hN ha M).eventually self_mem_nhdsWithin] with l hi hj hs hp
    exact ⟨lt_of_lt_of_le hp hi.1.1,hj.1.2.trans_lt (hs.trans_le hi.1.1)⟩
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_iff.mp (endpt_down hN ha M)).1
    (tendsto_nhdsWithin_iff.mp (endpt_down hN ha (-M))).1
    (hh.mono fun _ hi => hi.1.1) (hh.mono fun _ hi => hi.1.2)
  refine extend (P := fun l h => |h-Real.sqrt a/Real.sqrt (AngularEnergy N l)| ≤
    M*(2*Real.sqrt a)/(l:ℝ)^3 ∧ P l h) hpos ht ?_
  filter_upwards [hh,interval_distance hN ha hM] with l hi hd
  exact ⟨hd _ hi.1,hi.2⟩



theorem crossing (h₃ : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (H : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∃ H : ℕ → ℝ, Down H ∧ StrictAnti H ∧ ∃ c > 0, ∃ M > 0, ∃ L > 0, ∀ᶠ l in atTop,
      |H l-Real.sqrt v.a/Real.sqrt (AngularEnergy N l)| ≤ M/(l:ℝ)^3 ∧
      Hit (seed N k I χ) U R k l (H l) L c := by
  obtain ⟨d,hd,M,hM,L,hL,c,hc,ε,hε,τ₀,ht,he⟩ := crosses h₃ hv hk H D
  have ha := hv.2.2.2.2.1
  obtain ⟨A,hA,hs,hh⟩ := sequence (P := fun l h => Hit (seed N k I χ) U R k l h L c)
    (by omega) ha hM (roots (by omega) hv hd hM hε ht he)
  exact ⟨A,hA,hs,c,hc,M*(2*Real.sqrt v.a),by positivity,L,hL,hh⟩


end Corner.ShellPerturb
