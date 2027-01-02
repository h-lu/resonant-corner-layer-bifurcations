module
public import Resonant.Reference.Integrated

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace NormalODE
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O K : Set X} {P : Set Y}
    {x e : X} {F G : X → Line} {σ t s : ℝ} {m n : ℤ} {i j k : ℕ}

def compress (z : (X × ℝ) × ℝ) := (z.1.1,z.2*z.1.2)
def radialStar (B : Set (X × ℝ)) := B ×ˢ unitI ⊆ compress ⁻¹' B

def peel (u : X × ℝ → Line) := avg (pd u (0,1) ∘ compress)
def center (u : X × ℝ → Line) := fun z : X × ℝ => u (z.1,0)

variable {B : Set (X × ℝ)} {u : X × ℝ → Line} {r : ℝ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma radialStar.at (hst : radialStar B) (hx : (x,r) ∈ B) {a : ℝ} (ha : a ∈ unitI) :
    (x,a*r) ∈ B := hst (a := ((x,r),a)) ⟨hx,ha⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma radialStar.base (hst : radialStar B) (hx : (x,r) ∈ B) : (x,0) ∈ B := by
  simpa only [zero_mul] using hst.at hx (left_mem_Icc.mpr zero_le_one)

lemma peel_eq (hu : Reg B u) (hst : radialStar B) (hx : (x,r) ∈ B) (s : ℝ) :
    u (x,r) s = u (x,0) s + r * peel u (x,r) s := by
  have hm (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : (x,t*r) ∈ B :=
    hst.at hx (by rwa [uIcc_of_le zero_le_one] at ht)
  let v := fun t => pd u (0,1) (x,t*r) s * r
  have hh (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun a => u (x,a*r) s) (v t) t := by
    have ht' : HasDerivAt (fun a => (x,a*r)) (r • ((0:X),(1:ℝ))) t := by
      simpa using! (hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).mul_const r)
    have h := ((hu.at_s (hm _ ht) s).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht'
    rw [map_smul,smul_eq_mul,mul_comm] at h
    exact h
  have hi : IntervalIntegrable v volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((((hu.dir (0,1)).at_s (hm _ ht) s).continuousAt.comp
      (f := fun a => (x,a*r)) (continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const))).mul
        continuousAt_const).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi
  simp only [one_mul,zero_mul,v,intervalIntegral.integral_mul_const] at he
  rw [peel,avg_val,mul_comm r]
  exact (sub_eq_iff_eq_add'.mp he.symm)

variable [FiniteDimensional ℝ X]

lemma peel_symbol (hu : Symbol B σ m u) (hb : IsOpen B) (hst : radialStar B) :
    Symbol B σ m (peel u) := by
  have ho := hb.preimage (show Continuous (compress (X := X)) from
    continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  exact avg_symbol (pull_symbol (hu.dir hb (0,1)) ho
    (fun _ _ => contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd))
    (mapsTo_preimage _ _)) ho hb hst

lemma center_symbol (hu : Symbol B σ m u) (hb : IsOpen B) (hst : radialStar B) :
    Symbol B σ m (center u) :=
  pull_symbol (A := fun z : X × ℝ => (z.1,0)) hu hb
    (fun _ _ => contDiffAt_fst.prodMk contDiffAt_const) (fun _ hz => hst.base hz)

end Corner.RefBuild
