module
public import Resonant.Shell.Degrees

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

def degree (i : ℕ) := 2*(i+1)
lemma even_degree (i : ℕ) : Even (degree i) := ⟨i+1,by rw [degree,two_mul]⟩
lemma pos_degree (i : ℕ) : 0 < degree i := by unfold degree; omega
lemma degree_strict : StrictMono degree := by intro i j h; unfold degree; omega

abbrev energy (v : Normal) (N l : ℕ) := Real.sqrt v.a / Real.sqrt (AngularEnergy N l)
abbrev scale (k : ℕ) := (k : ℝ)+4
abbrev exponent (N : ℕ) := 3*((N-1:ℕ):ℝ)+1

structure TailAt (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line)
    (U : Family N) (H : ℕ → ℝ) (c C : ℝ) : Prop where
  upper : 0 < C
  gap : 0 < c
  down : Down (H ∘ degree)
  central : Center (seeded N k I χ) U (H ∘ degree) (offset N ∘ degree)
    ((k:ℝ)+3) (3*((N-1:ℕ):ℝ)) c
  close : ∀ᶠ i in atTop, |H (degree i) - energy v N (degree i)| ≤ C/(degree i:ℝ)^3

lemma even_tail (hw : ZonalWitness v N k I χ U R H) :
    ∃ c C, TailAt v N k I χ U H c C := by
  obtain ⟨_,_,_,hh,_,c,hc,C,hC,he⟩ := hw
  have ht := degree_strict.tendsto_atTop.eventually he
  refine ⟨c,C,hC,hc,sub_down hh degree_strict,?_,ht.mono fun _ h => h.1⟩
  filter_upwards [ht] with i hi
  obtain ⟨_,hn,hg,ψ,_,_,hψ,_,_,_,hm⟩ := hi
  refine ⟨hn,fun b hb hb' => ?_,ψ,hψ,?_⟩
  · simpa only [Function.comp_apply,← Real.rpow_natCast_mul, ← Real.rpow_natCast,
      Nat.cast_add,Nat.cast_ofNat] using hg b hb hb'
  simpa only [Function.comp_apply,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    using hm (even_degree i)

lemma linked (hN : 2 ≤ N) (hw : ZonalWitness v N k I χ U R H)
    (hd : Geometry d) (hj : SphereJets v d k I χ) (hv : Reference v d (sphere N) V) :
    Linked v (seeded N k I χ) d (sphere N) U V := by
  have hu : Reference v (seeded N k I χ) (sphere N) U := by
    rw [← seed_surface (k := k) (I := I) (χ := χ)]
    exact hw.1
  exact ⟨seed_geometry hN hj.1,hd,full_label seed_surface,hj.2.1,
    fun x hx i => (hj.2.2.1 x hx i).symm,fun x hx i => (hj.2.2.2 x hx i).symm,hu,hv⟩

end Corner.Shell
