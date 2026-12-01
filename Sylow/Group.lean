structure FinGroup (n: Nat) where
    set : Fin n
    mul : Fin n → Fin n → Fin n
    one : Fin n
    inv : Fin n → Fin n
    mul_assoc : ∀ (a b c : Fin n), mul (mul a b) c = mul a (mul b c)
    mul_one : ∀ (a : Fin n), mul a one = a
    one_mul : ∀ (a : Fin n), mul one a = a
    mul_inv : ∀ (a : Fin n), mul a (inv a) = one
    inv_mul : ∀ (a : Fin n), mul (inv a) a = one

structure FinGroupHom (G : FinGroup n)(H : FinGroup m) where
    map : Fin n → Fin m
    is_hom : ∀ (a b : Fin n), map (G.mul a b) = H.mul (map a) (map b)

structure FinGroupAction (G: FinGroup n)(m : Nat) where
    map : Fin n → Fin m → Fin m
    one_act : ∀ (x : Fin m), map G.one x = x
    is_assoc : ∀ (a b : Fin n), ∀ (x : Fin m),
                         map (G.mul a b) x = map b (map a x)

structure SubGroup where
    G : FinGroup n
    H : FinGroup m



def Divides (a b : Nat) : Prop := ∃ (k : Nat), b = k * a

def Prime (p : Nat) : Prop := ∀ (a : Nat), Divides a p → (a = 1) ∨ (a = p)

def Coprime (a b : Nat) : Prop :=
¬ ∃ (c : Nat), (c ≠ 1) ∧ (Divides c a) ∧ (Divides c b)

def conj (G: FinGroup n): FinGroupAction G n :=
    {
        map := fun g x => G.mul (G.mul (G.inv g) x) g
        one_act := by
            sorry

        is_assoc := by
            sorry


    }

theorem lemma_1
(G : FinGroup n)(hn : n = p^k*m)(hp : Prime p)(hpm : ¬ Divides p m) :
True := by
    sorry
